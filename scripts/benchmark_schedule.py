"""Run a local ABBA comparison of replay orders, on four independent queues."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter

from math_miner.__main__ import replay
from math_miner.archive import check_archive
from math_miner.plan import MinerError, load_json
from math_miner.release import timing
from math_miner.workspace import Workspace


def measure(case, seed, archive, jobs, order):
    reference = load_json(archive / "receipt.json")
    with TemporaryDirectory(dir=seed.parent, prefix=".schedule-") as folder:
        started = perf_counter()
        run = Workspace.prepare(case, Path(folder) / "run", reuse_build=seed)
        prepared = perf_counter()
        receipt = replay(run, case / "proofs", False, jobs=jobs, order=order)["verification"]
        verified = perf_counter()
        if receipt != reference:
            raise MinerError("Replay receipt differs from the reference archive.")
        check_archive(case, archive, run.root, require_manifest=True)
        history = run.history()
        return {
            "case": case.name, "order": order, "jobs": jobs,
            "solution_sha256": receipt["solution_sha256"], "receipt_matched": True,
            "targets": len(receipt["targets"]),
            "prepare_seconds": round(prepared - started, 2),
            "replay_and_verify_seconds": round(verified - prepared, 2),
            **timing(run.plan, history),
            "start_order": [e["block"] for e in sorted(history, key=lambda e: e["started_at"])],
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("seed", type=Path, help="Existing trusted local build of the case")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--depth-first", action="store_true", help="Swap A and B")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be at least one")
    check_archive(args.case, args.archive, args.seed, require_manifest=True)
    a, b = ("depth", "plan") if args.depth_first else ("plan", "depth")
    for order in (a, b, b, a):
        sample = measure(args.case, args.seed, args.archive, args.jobs, order)
        print(json.dumps(sample, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
