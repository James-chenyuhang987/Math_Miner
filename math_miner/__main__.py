"""Command line entry point for Math Miner."""

import argparse
import json
import sqlite3
import sys
from pathlib import Path

from .paper import init_blueprint
from .plan import MinerError, PaperPlan, read_plan
from .revision import carry_proofs
from .search import lookup
from .workspace import Workspace


def run_demo(root, comparator):
    example = Path(__file__).resolve().parents[1] / "examples" / "odd-sum"
    run = Workspace.prepare(example, root)
    return replay(run, example / "proofs", comparator)


def replay(run, proof_dir, comparator):
    completed = []
    while claim := run.claim("replay"):
        key, token = claim["block"], claim["token"]
        proof = proof_dir / f"{key}.json"
        completed.append(run.submit_file(key, token, proof, release_on_read_error=True)["block"])
    return {"run": str(run.root), "completed_blocks": completed, "verification": run.verify(comparator)}


def main():
    parser = argparse.ArgumentParser(description="Plan and verify mathematical formalization tasks.")
    commands = parser.add_subparsers(dest="command", required=True)
    descriptions = {
        "init": "Start a paper blueprint from a local UTF-8 source excerpt.",
        "plan": "Validate the blueprint and derive the task dependencies.",
        "graph": "Render the reviewed dependencies as a Mermaid Markdown document.",
        "lookup": "Search Loogle for candidate Lean declarations.",
        "prepare": "Freeze a reviewed case and type-check its Lean interfaces.",
        "status": "Show ready, blocked, claimed and verified tasks.",
        "history": "Show submitted proof attempts and their Lean check duration.",
        "carry": "Recheck matching proofs from an earlier run and report what changed.",
        "claim": "Claim one ready block and obtain its task packet.",
        "submit": "Check proof terms and complete a claimed block.",
        "release": "Return a claimed block to the queue.",
        "verify": "Build and check the full solution.",
        "replay": "Submit a directory of proof terms through the task queue and verify the result.",
        "demo": "Run the bundled sum of odd numbers example.",
    }
    for command, help_text in descriptions.items():
        sub = commands.add_parser(command, help=help_text)
        if command in {"init", "plan", "graph", "prepare"}:
            sub.add_argument("case", type=Path)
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
        if command not in {"init", "plan", "graph", "lookup"}:
            sub.add_argument("run", type=Path)
        if command == "prepare":
            sub.add_argument("--reuse-dependencies", type=Path, metavar="LAKE_PROJECT")
        if command == "claim":
            sub.add_argument("worker")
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
            case "prepare":
                result = Workspace.prepare(args.case, args.run, args.reuse_dependencies).status()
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
                    case "verify":
                        result = run.verify(args.comparator)
                    case "replay":
                        result = replay(run, args.proof_dir, args.comparator)
    except (MinerError, OSError, ValueError, KeyError, TypeError, AttributeError, sqlite3.Error) as error:
        print(f"math-miner: {error}", file=sys.stderr)
        return 1
    print(json.dumps(result, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
