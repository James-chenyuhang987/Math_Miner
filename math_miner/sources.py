"""Materialize reviewed Lean sources. Fetching is always explicit and never runs Lean."""

from __future__ import annotations

import hashlib
import tarfile
import time
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import NamedTemporaryFile

from .plan import LEAN_NAME, MinerError, identifier, load_json, local_file

MAX_SIZE = 4 * 1024 * 1024


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_lock(root, relative):
    lock = load_json(root / local_file(root, relative))
    if (not isinstance(lock, dict) or type(lock.get("version")) is not int or lock["version"] != 1
            or not isinstance(lock.get("modules"), list) or not lock["modules"]):
        raise MinerError("Expected a version 1 source lock with a nonempty module list.")
    part = r"[A-Za-z0-9_-][A-Za-z0-9_.-]*"
    identifier(lock["repo"], "GitHub owner/repository", f"{part}/{part}")
    identifier(lock["revision"], "GitHub commit", "[a-f0-9]{40}")
    if lock["prefix"] != "":
        identifier(lock["prefix"], "GitHub directory", f"{part}(?:/{part})*")
    seen = set()
    for entry in lock["modules"]:
        if not isinstance(entry, dict):
            raise MinerError("Each locked module must be an object.")
        name = identifier(entry["name"], "locked module name", LEAN_NAME)
        if "origin" in entry:
            origin = entry["origin"]
            if (not isinstance(origin, dict) or set(origin) != {"repo", "revision", "path"}
                    or "path" in entry):
                raise MinerError(f"Invalid or ambiguous origin in {name}")
            identifier(origin["repo"], "GitHub owner/repository", f"{part}/{part}")
            identifier(origin["revision"], "GitHub commit", "[a-f0-9]{40}")
            identifier(origin["path"], "upstream Lean path", rf"(?:{part}/)*{part}\.lean")
        elif "path" in entry:
            identifier(entry["path"], "upstream Lean path", rf"(?:{part}/)*{part}\.lean")
        if name.casefold() in seen:
            raise MinerError(f"Duplicate locked module: {name}")
        seen.add(name.casefold())
        for field in ("upstream_sha256", "sha256"):
            identifier(entry[field], field, "[a-f0-9]{64}")
        end = 0
        for first, last in entry.get("keep_lines", []):
            if type(first) is not int or type(last) is not int or not end < first <= last:
                raise MinerError(f"Invalid line ranges in {name}")
            end = last
        for old, new in entry.get("replace", []):
            if not isinstance(old, str) or not old or not isinstance(new, str):
                raise MinerError(f"Invalid literal replacement in {name}")
    return lock


def module_path(entry):
    return Path(*entry["name"].split(".")).with_suffix(".lean")


def cache_file(root, entry):
    path = root / ".math-miner" / "sources" / (entry["sha256"] + ".lean")
    if path.resolve() != path:
        raise MinerError(f"Source cache must not use symlinks: {path}")
    return path


def transform(entry, raw):
    name = entry["name"]
    if len(raw) > MAX_SIZE or sha(raw) != entry["upstream_sha256"]:
        raise MinerError(f"Upstream size or SHA-256 mismatch for {name}")
    text = raw.decode("utf-8")
    for old, new in entry.get("replace", []):
        if text.count(old) != 1 or len(text) + len(new) > MAX_SIZE:
            raise MinerError(f"Expected one matching passage in {name}")
        text = text.replace(old, new)
    if ranges := entry.get("keep_lines"):
        lines = text.splitlines(keepends=True)
        if ranges[-1][-1] > len(lines):
            raise MinerError(f"Line range outside {name}")
        text = "".join("".join(lines[a - 1:b]) for a, b in ranges)
    result = text.encode("utf-8")
    if sha(result) != entry["sha256"]:
        raise MinerError(f"Adapted SHA-256 mismatch for {name}")
    return result


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None


def download(url):
    opener = urllib.request.build_opener(NoRedirect)
    for attempt in range(3):
        try:
            with opener.open(url, timeout=30) as response:
                return response.read(MAX_SIZE + 1)
        except (OSError, urllib.error.URLError) as error:
            if attempt == 2 or (isinstance(error, urllib.error.HTTPError) and error.code < 500):
                raise MinerError(f"Cannot fetch {url}: {error}. A pinned local copy can be read "
                                 "with --from-dir or --from-tar.") from error
            time.sleep(attempt + 1)


def archive_member(lock, entry):
    """Expected path inside a GitHub tar archive of the pinned revision."""
    origin = entry.get("origin", lock)
    name = origin["repo"].split("/")[1]
    if "origin" in entry:
        path = entry["origin"]["path"]
    else:
        path = (Path(lock["prefix"]) / entry.get("path", module_path(entry))).as_posix()
    return f"{name}-{origin['revision']}/{path}"


def read_source_archives(archives, wanted):
    """Stream only named regular files into memory. No archive paths are written to disk."""
    sources = {}
    for path in archives:
        try:
            with tarfile.open(path, mode="r|*") as archive:
                for member in archive:
                    if member.name not in wanted:
                        continue
                    if member.name in sources:
                        raise MinerError(f"Duplicate locked source in archives: {member.name}")
                    if not member.isfile() or not 0 <= member.size <= MAX_SIZE:
                        raise MinerError(f"Invalid locked archive member: {member.name}")
                    with archive.extractfile(member) as stream:
                        sources[member.name] = stream.read(MAX_SIZE + 1)
        except (tarfile.TarError, EOFError, OSError) as exc:
            raise MinerError(f"Cannot read source archive {path}: {exc}") from exc
    missing = wanted - sources.keys()
    if missing:
        raise MinerError(f"Missing locked source in archives: {min(missing)}")
    return sources


def fetch_sources(case, source_dir=None, *, source_archives=()):
    if source_dir is not None and source_archives:
        raise MinerError("Choose either a source directory or source archives.")
    root = case.resolve()
    relative = load_json(root / "case.json").get("lean", {}).get("module_lock")
    if not relative:
        raise MinerError("This case has no lean.module_lock.")
    lock = read_lock(root, relative)
    base = f"https://raw.githubusercontent.com/{lock['repo']}/{lock['revision']}/"
    if lock["prefix"]:
        base += lock["prefix"] + "/"
    source = source_dir.resolve() if source_dir is not None else None
    pending = []
    for entry in lock["modules"]:
        target = cache_file(root, entry)
        if not target.is_file() or sha(target.read_bytes()) != entry["sha256"]:
            pending.append(entry)
    wanted = {archive_member(lock, e) for e in pending} if source_archives else set()
    raw_files = read_source_archives(source_archives, wanted) if wanted else {}

    def fetch(entry):
        target = cache_file(root, entry)
        path = module_path(entry)
        location = entry.get("origin", {})
        upstream_path = Path(location.get("path", entry.get("path", path)))
        if source_archives:
            raw = raw_files[archive_member(lock, entry)]
        elif source is None:
            url = base
            if location:
                url = f"https://raw.githubusercontent.com/{location['repo']}/{location['revision']}/"
            raw = download(url + upstream_path.as_posix())
        else:
            with (source / local_file(source, upstream_path)).open("rb") as file:
                raw = file.read(MAX_SIZE + 1)
        checked = transform(entry, raw)
        target.parent.mkdir(parents=True, exist_ok=True)
        with NamedTemporaryFile(dir=target.parent, delete=False) as file:
            temp = Path(file.name)
            try:
                file.write(checked)
                file.close()
                temp.replace(target)
            finally:
                temp.unlink(missing_ok=True)

    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(fetch, pending))
    return {"repo": lock["repo"], "revision": lock["revision"],
            "overrides": [m["origin"] for m in lock["modules"] if "origin" in m],
            "fetched": len(pending), "cached": len(lock["modules"]) - len(pending)}
