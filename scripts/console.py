"""Serve the theorem desk on loopback, with one explicit read-only run."""

from __future__ import annotations

import argparse
import json
import re
import sqlite3
from contextlib import closing
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

from math_miner.plan import MinerError, load_json
from math_miner.schedule import block_order
from math_miner.workspace import Workspace
from scripts.export_console import CASE, OUTPUT, ROOT, project

ASSETS = {
    "index.html", "desk.css", "desk.js", "layout.js", "library.js", "erdos.js", "planner.js", "blueprint.js",
    "designs.html", "case.js", "replay.js", "console.js", "console.css", "gallery.js", "gallery.css",
}
MIME = {".html": "text/html", ".js": "text/javascript", ".css": "text/css"}
ARCHIVE_MIME = {"Solution.lean": "text/plain", "receipt.json": "application/json"}


def archived_result(request):
    """Serve only public proof and receipt files, never data from a local run."""
    match = re.fullmatch(r"/verified/([a-z][a-z0-9_-]*)/(Solution\.lean|receipt\.json)", request)
    if not match:
        return None
    case, filename = match.groups()
    verified = ROOT / "verified"
    path = verified / case / filename
    if not path.is_file() or path.resolve() != path:
        return None
    return path


def run_data(path):
    """Check the frozen input, take a single read snapshot, and expose no proof bodies."""
    run = Workspace(path)
    key = CASE if run.plan.case == load_json(ROOT / "examples" / CASE / "case.json") else "local-run"
    result = project(run.plan, key)
    with closing(sqlite3.connect(run.database_path.as_uri() + "?mode=ro", uri=True, timeout=2)) as db:
        db.row_factory = sqlite3.Row
        states = run.states(db)
    for block in result["blocks"]:
        row = states[block["key"]]
        block.update(state=row["state"], gaps=row["gaps"])
        if row["state"] == "claimed":
            block["worker"] = row["worker"]
    ranked = block_order(run.plan, "depth")
    candidate = next((k for k in ranked if states[k]["state"] == "ready"), None)
    result["recommended"] = run.plan.block_order.index(candidate) + 1 if candidate else None
    return result


class DeskHandler(BaseHTTPRequestHandler):
    def do_GET(self):
        host = f"127.0.0.1:{self.server.server_port}"
        if (self.headers.get("Host") != host or
                self.headers.get("Origin", f"http://{host}") != f"http://{host}" or
                self.headers.get("Sec-Fetch-Site", "none") not in ("same-origin", "none")):
            self.send_error(403)
            return
        request = self.path.partition("?")[0]
        if request == "/run.json":
            try:
                data = run_data(self.server.run_path)
            except (OSError, sqlite3.Error, MinerError, ValueError, KeyError, TypeError):
                self.send_error(503, "Run unavailable")
                return
            payload = json.dumps(data, ensure_ascii=False).encode()
            kind = "application/json"
        elif (result := archived_result(request)) is not None:
            payload = result.read_bytes()
            kind = ARCHIVE_MIME[result.name]
        else:
            name = "index.html" if request == "/" else request.removeprefix("/")
            path = OUTPUT.parent / name
            if name not in ASSETS or not path.is_file() or path.is_symlink():
                self.send_error(404)
                return
            payload = path.read_bytes()
            kind = MIME[path.suffix]
            if name == "index.html":
                payload = payload.replace(b"<head>", b'<head><meta name="math-miner-run" content="attached">', 1)
        self.send_response(200)
        self.send_header("Content-Type", f"{kind}; charset=utf-8")
        self.send_header("Content-Length", str(len(payload)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Cross-Origin-Resource-Policy", "same-origin")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.end_headers()
        self.wfile.write(payload)

    def log_request(self, code="-", size="-"):
        if code != 200:
            super().log_request(code, size)


def server_for(path, port=0):
    run_data(path)
    server = ThreadingHTTPServer(("127.0.0.1", port), DeskHandler)
    server.run_path = path.resolve()
    return server


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="A prepared Math Miner run")
    parser.add_argument("--port", type=int, default=8765)
    args = parser.parse_args()
    if not 0 <= args.port <= 65535:
        parser.error("Port must be between 0 and 65535")
    try:
        with server_for(args.run, args.port) as server:
            print(f"http://127.0.0.1:{server.server_port}/", flush=True)
            server.serve_forever()
    except (MinerError, OSError, sqlite3.Error, ValueError) as exc:
        parser.error(str(exc))
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
