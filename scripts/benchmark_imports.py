"""Compare recursive archive checks with and without sharing during a Plan load."""

import argparse
from collections import Counter
import json
from pathlib import Path
from time import perf_counter
from unittest.mock import patch

from math_miner import archive
from math_miner.plan import MinerError, Plan
from math_miner.sources import sha


def measure(case, repeat, share):
    counts = Counter()
    check, resolve = archive._check_archive, archive.resolve_import

    def checked(plan, *args, **kwargs):
        counts[plan.root.name] += 1
        return check(plan, *args, **kwargs)

    def unshared(root, spec, lean, cache):
        # Create a fresh cache for each edge to reproduce a recursive tree walk.
        return resolve(root, spec, lean)

    times = []
    previous = None
    with patch.object(archive, "_check_archive", checked), patch.object(
            archive, "resolve_import", resolve if share else unshared):
        for _ in range(repeat):
            counts.clear()
            started = perf_counter()
            plan = Plan(case)
            times.append(round(perf_counter() - started, 4))
            hashes = {name.as_posix(): sha(data) for name, data in plan.generated_modules.items()}
            if previous is not None and previous != (counts, hashes):
                raise MinerError(f"Unstable archive checks or generated modules for {case}")
            previous = counts.copy(), hashes
    return {
        "case": case.name, "modules": len(hashes),
        "archives": sum(counts.values()), "by_case": dict(counts), "seconds": times,
        "generated_sha256": sha(json.dumps(hashes, sort_keys=True).encode()),
    }


def compare(case, repeat):
    runs = [measure(case, repeat, shared) for shared in (False, True)]
    if runs[0]["generated_sha256"] != runs[1]["generated_sha256"]:
        raise MinerError(f"Generated modules differ for {case}")
    return dict(zip(("per_edge", "per_load"), runs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", type=Path, nargs="+")
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    print(json.dumps([compare(case, args.repeat) for case in args.cases], indent=2))


if __name__ == "__main__":
    main()
