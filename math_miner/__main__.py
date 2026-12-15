"""Command line entry point for Math Miner."""

import argparse
import json
import sqlite3
import sys
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
from uuid import uuid4

from .archive import build_import, check_archive
from .discover import discover
from .paper import init_blueprint
from .plan import MinerError, PaperPlan, load_json, read_plan
from .release import export_archive, replay_imports
from .revision import carry_proofs
from .schedule import block_order, schedule_report
from .search import lookup
from .sources import fetch_sources
from .split import split_run
from .trace import trace_run
from .workspace import Workspace


def run_demo(root, comparator):
    example = Path(__file__).resolve().parents[1] / "examples" / "odd-sum"
    run = Workspace.prepare(example, root)
    return replay(run, example / "proofs", comparator)


def _check_claim(run, claim, proof_dir, overlay=None):
    key, token = claim["block"], claim["token"]
    try:
        path = proof_dir / f"{key}.json"
        if overlay is not None:
            override = overlay / path.name
            if override.exists() or override.is_symlink():
                path = override
        return run.submit_file(key, token, path)
    finally:
        run.drop_automatic_claim(key, token)


def replay(run, proof_dir, comparator, *, keep_going=False, jobs=1, overlay=None, order="plan"):
    if jobs < 1:
        raise MinerError("--jobs must be at least one.")
    if overlay is not None and not overlay.is_dir():
        raise MinerError(f"Overlay directory does not exist: {overlay}")
    completed = []
    failures = {}
    priority = block_order(run.plan, order)
    # Claims are made only by this scheduler. Each check gets its own token and
    # Lean input file. Failed blocks are skipped until the next invocation.
    pending = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while True:
            while len(pending) < jobs:
                claim = run.claim(f"replay-{uuid4().hex}", exclude=failures.keys() | set(pending.values()),
                                  order=priority)
                if claim is None:
                    break
                try:
                    future = pool.submit(_check_claim, run, claim, proof_dir, overlay)
                except BaseException:
                    run.drop_automatic_claim(claim["block"], claim["token"])
                    raise
                pending[future] = claim["block"]
            if not pending:
                break
            for future in wait(pending, return_when=FIRST_COMPLETED).done:
                key = pending.pop(future)
                try:
                    future.result()
                except MinerError as error:
                    failures[key] = str(error)
                    if not keep_going:
                        raise
                else:
                    completed.append(key)
    if failures:
        states = run.status()["blocks"]
        return {
            "run": str(run.root), "completed_blocks": completed, "failed_blocks": failures,
            "blocked_blocks": {key: {"waiting_for": state["waiting_for"], "gaps": state["gaps"]}
                               for key, state in states.items() if state["state"] == "blocked"},
            "claimed_blocks": [key for key, state in states.items() if state["state"] == "claimed"],
            "verification": {"status": "not_run"},
        }
    return {"run": str(run.root), "completed_blocks": completed, "verification": run.verify(comparator)}


def main():
    parser = argparse.ArgumentParser(description="Plan and verify mathematical formalization tasks.")
    commands = parser.add_subparsers(dest="command", required=True)
    descriptions = {
        "init": "Start a paper blueprint from a local UTF-8 source excerpt.",
        "plan": "Validate the blueprint and derive the task dependencies.",
        "graph": "Render the reviewed dependencies as a Mermaid Markdown document.",
        "lookup": "Search Loogle for candidate Lean declarations.",
        "fetch": "Fetch locked Lean modules and verify source and adapted hashes without compiling.",
        "check-archive": "Compare the proof terms, generated Lean, graphs and verification receipt.",
        "replay-imports": "Recheck Solution and its imports from an empty Lean environment.",
        "export": "Publish a checked local run to a new archive directory.",
        "import-spec": "Pin a selection of verified declarations for use in a sibling case.",
        "prepare": "Freeze a reviewed case and type-check its Lean interfaces.",
        "status": "Show ready, blocked, claimed and verified tasks.",
        "history": "Show submitted proof attempts and their Lean check duration.",
        "schedule": "Compare replay orders with successful check durations from an archive.",
        "carry": "Recheck matching proofs from an earlier run and report what changed.",
        "claim": "Claim one ready block and obtain its task packet.",
        "submit": "Check proof terms and complete a claimed block.",
        "release": "Return a claimed block to the queue.",
        "split": "Check a proposed decomposition and optionally prepare a new run.",
        "discover": "Find missing Lean prerequisites in a complete candidate proof directory.",
        "trace": "Compare the elaborated Lean dependencies with the reviewed plan.",
        "verify": "Build and check the full solution.",
        "replay": "Submit a directory of proof terms through the task queue and verify the result.",
        "demo": "Run the bundled sum of odd numbers example.",
    }
    for command, help_text in descriptions.items():
        sub = commands.add_parser(command, help=help_text)
        if command in {"init", "plan", "graph", "prepare", "fetch", "check-archive", "import-spec",
                       "export", "schedule", "replay-imports"}:
            sub.add_argument("case", type=Path)
        if command == "schedule":
            sub.add_argument("archive", type=Path)
            sub.add_argument("--jobs", type=int, default=2, metavar="N")
        if command == "import-spec":
            sub.add_argument("declarations", nargs="+", metavar="DECL_ID")
        if command == "check-archive":
            sub.add_argument("archive", type=Path)
            sub.add_argument("--run", type=Path, help="Also check all frozen inputs and the queue.")
            sub.add_argument("--require-manifest", action="store_true", help="Reject earlier unsealed archives.")
        if command == "fetch":
            source = sub.add_mutually_exclusive_group()
            source.add_argument("--from-dir", type=Path, help="Read the upstream module tree locally, offline.")
            source.add_argument("--from-tar", type=Path, action="append", default=[], metavar="ARCHIVE",
                                help="Read a local GitHub commit tarball. Repeat for multiple sources.")
        if command == "init":
            sub.add_argument("source", type=Path)
            sub.add_argument("--target", required=True, metavar="ID")
            sub.add_argument("--statement", required=True)
            sub.add_argument("--title")
            sub.add_argument("--lines", type=int, nargs=2, metavar=("FIRST", "LAST"))
            sub.add_argument("--locator", help="Paper page, section or theorem number.")
            sub.add_argument("--url", help="Published source URL.")
        if command in {"plan", "graph"}:
            sub.add_argument("--paper-only", action="store_true", help="Ignore unfinished Lean metadata.")
        if command == "lookup":
            sub.add_argument("query")
            sub.add_argument("--limit", type=int, default=10)
        if command not in {"init", "plan", "graph", "lookup", "fetch", "check-archive", "import-spec", "schedule"}:
            sub.add_argument("run", type=Path)
        if command == "prepare":
            group = sub.add_mutually_exclusive_group()
            group.add_argument("--reuse-dependencies", type=Path, metavar="LAKE_PROJECT")
            group.add_argument("--reuse-build", type=Path, metavar="TRUSTED_RUN",
                               help="Seed unchanged support modules and dependencies from an indexed local run.")
        if command == "replay-imports":
            sub.add_argument("archive", type=Path)
            sub.add_argument("--timeout", type=int, default=3600, metavar="SECONDS",
                             help="Time limit for leanchecker --fresh (default 3600 seconds).")
        if command == "export":
            sub.add_argument("archive", type=Path)
            sub.add_argument("--leanchecker", action="store_true", help="Replay all project modules before publishing.")
        if command == "claim":
            sub.add_argument("worker")
        if command == "split":
            sub.add_argument("proposal", type=Path)
            sub.add_argument("--prepare", type=Path, metavar="NEW_RUN", help="Freeze the revised plan in a new run.")
        if command == "discover":
            sub.add_argument("proof_dir", type=Path)
            sub.add_argument("--prepare", type=Path, metavar="NEW_RUN",
                             help="Prepare a fresh queue with the additional Lean prerequisites.")
        if command == "trace":
            sub.add_argument("--strict", action="store_true", help="Exit nonzero if the graph needs review.")
        if command == "history":
            sub.add_argument("--block")
        if command == "carry":
            sub.add_argument("previous", type=Path)
        if command in {"submit", "release"}:
            sub.add_argument("block")
            sub.add_argument("token")
        if command == "submit":
            sub.add_argument("proof", type=Path)
        if command == "replay":
            sub.add_argument("proof_dir", type=Path)
            sub.add_argument("--order", choices=("plan", "depth"), default="plan",
                             help="For ready blocks, follow the frozen plan or prefer longer downstream chains.")
            sub.add_argument("--overlay", type=Path, metavar="DIR",
                             help="Use replacement and new block JSON files from DIR when present.")
            sub.add_argument("--jobs", type=int, default=1, metavar="N",
                             help="Check up to N independent proof blocks concurrently (default 1).")
            sub.add_argument("--keep-going", action="store_true",
                             help="Check independent blocks after a failure. Exit nonzero on any failure.")
        if command == "release":
            sub.add_argument("--note", default="Released by worker")
        if command in {"verify", "demo", "replay"}:
            sub.add_argument("--comparator", action="store_true", help="Require Lake Comparator as well.")

    args = parser.parse_args()
    try:
        match args.command:
            case "init":
                result = init_blueprint(
                    args.case, args.source, args.target, args.statement, title=args.title,
                    lines=args.lines, locator=args.locator, url=args.url,
                )
            case "plan":
                plan = PaperPlan(args.case) if args.paper_only else read_plan(args.case)
                result = plan.summary()
            case "graph":
                plan = PaperPlan(args.case) if args.paper_only else read_plan(args.case)
                print(plan.proof_graph(), end="")
                return 0
            case "lookup":
                result = lookup(args.query, args.limit)
            case "fetch":
                result = fetch_sources(args.case, args.from_dir, source_archives=args.from_tar)
            case "check-archive":
                result = check_archive(args.case, args.archive, args.run, require_manifest=args.require_manifest)
            case "replay-imports":
                result = replay_imports(args.case, args.run, args.archive, timeout=args.timeout)
            case "schedule":
                result = schedule_report(args.case, args.archive, args.jobs)
            case "export":
                result = export_archive(args.case, args.run, args.archive, leanchecker=args.leanchecker)
            case "import-spec":
                source = args.case.resolve()
                result, _ = build_import(source, source.parent.parent / "verified" / source.name,
                                         args.declarations)
            case "prepare":
                run = Workspace.prepare(args.case, args.run, args.reuse_dependencies, reuse_build=args.reuse_build)
                result = run.status()
                if args.reuse_build:
                    result["build_reuse"] = load_json(run.root / "build-reuse.json")
            case "demo":
                result = run_demo(args.run, args.comparator)
            case _:
                run = Workspace(args.run)
                match args.command:
                    case "status":
                        result = run.status()
                    case "history":
                        result = run.history(args.block)
                    case "carry":
                        result = carry_proofs(run, args.previous)
                    case "claim":
                        result = run.claim(args.worker)
                    case "submit":
                        result = run.submit_file(args.block, args.token, args.proof)
                    case "release":
                        run.release(args.block, args.token, args.note)
                        result = {"block": args.block, "state": "released"}
                    case "split":
                        result = split_run(run, load_json(args.proposal), args.prepare)
                    case "discover":
                        result = discover(run, args.proof_dir, args.prepare)
                    case "trace":
                        result = trace_run(run)
                    case "verify":
                        result = run.verify(args.comparator)
                    case "replay":
                        result = replay(run, args.proof_dir, args.comparator, keep_going=args.keep_going,
                                        jobs=args.jobs, overlay=args.overlay, order=args.order)
    except (MinerError, OSError, ValueError, KeyError, TypeError, AttributeError, sqlite3.Error) as error:
        print(f"math-miner: {error}", file=sys.stderr)
        return 1
    print(json.dumps(result, ensure_ascii=False, indent=2))
    if args.command == "trace" and args.strict and result["status"] != "matched":
        return 1
    if args.command == "replay" and result.get("failed_blocks"):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
