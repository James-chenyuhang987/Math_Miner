"""Ready-block priorities and offline analysis of replay schedules."""

from __future__ import annotations

from math import isfinite

from .archive import check_archive
from .plan import MinerError, Plan, load_json
from .release import timing


def longest_chains(plan, weights):
    """Bottom levels of a validated DAG, including the block's own weight."""
    costs = dict(weights)
    successor = {}
    for child in reversed(plan.block_order):
        for parent in plan.block_graph[child]:
            candidate = weights[parent] + costs[child]
            if candidate > costs[parent]:
                costs[parent] = candidate
                successor[parent] = child
    chain = []
    step = max(plan.block_order, key=costs.get, default=None)
    while step is not None:
        chain.append(step)
        step = successor.get(step)
    return costs, chain


def block_order(plan, order):
    """Tie-break by the frozen order. This never changes prerequisite checks."""
    if order == "plan":
        return tuple(plan.block_order)
    if order != "depth":
        raise MinerError(f"Unknown replay order: {order}")
    depth, _ = longest_chains(plan, dict.fromkeys(plan.block_order, 1))
    return tuple(sorted(plan.block_order, key=depth.get, reverse=True))


def simulate(plan, durations, order, jobs):
    """Fixed service times, no preparation or verification, and no retries."""
    if jobs < 1:
        raise MinerError("--jobs must be at least one.")
    pending = list(block_order(plan, order))
    done, active = set(), {}
    now = 0.0
    while pending or active:
        for block in pending.copy():
            if len(active) == jobs:
                break
            if done.issuperset(plan.block_graph[block]):
                active[block] = now + durations[block]
                pending.remove(block)
        if not active:
            raise MinerError("No eligible block in the remaining schedule.")
        now = min(active.values())
        for block, finish in list(active.items()):
            if finish == now:
                done.add(block)
                del active[block]
    return now


def schedule_report(case, archive, jobs):
    """Check the case first. Keep older, unsealed histories explicitly labelled."""
    if jobs < 1:
        raise MinerError("--jobs must be at least one.")
    checks = check_archive(case, archive)
    path = archive / "history.json"
    if not path.is_file() or path.is_symlink():
        raise MinerError("The archive has no regular history.json. Cannot simulate missing times.")
    plan = Plan(case)
    history = load_json(path)
    if not isinstance(history, list):
        raise MinerError("Invalid history.json.")
    for attempt in history:
        if not isinstance(attempt, dict):
            raise MinerError("Invalid history entry.")
        for key in ("claimed_at", "started_at", "finished_at", "check_seconds"):
            value = attempt.get(key)
            if key == "check_seconds" and value is None and attempt.get("phase") != "lean":
                continue
            if type(value) not in (int, float) or not isfinite(value) or value < 0:
                raise MinerError(f"Invalid history value for {key}.")
    observed = timing(plan, history)
    durations = {h["block"]: h["check_seconds"] for h in history if h["outcome"] == "passed"}
    costs, chain = longest_chains(plan, durations)
    critical = max(costs.values(), default=0)
    work = sum(durations.values())
    return {
        "manifest": checks["manifest"],
        "blocks": len(plan.blocks),
        "observed": observed,
        "simulation": {
            "jobs": jobs,
            "excluded_attempts": len(history) - len(durations),
            "successful_work_seconds": round(work, 3),
            "critical_path": chain,
            "critical_path_seconds": round(critical, 3),
            "lower_bound_seconds": round(max(critical, work / jobs), 3),
            "makespan_seconds": {key: round(simulate(plan, durations, key, jobs), 3)
                                 for key in ("plan", "depth")},
        },
    }
