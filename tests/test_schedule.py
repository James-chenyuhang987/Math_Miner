from pathlib import Path
from types import SimpleNamespace
import shutil
import tempfile
import unittest

from math_miner.__main__ import replay
from math_miner.plan import MinerError, Plan, load_json, save_json
from math_miner.schedule import block_order, longest_chains, schedule_report, simulate
from math_miner.workspace import Workspace


ROOT = Path(__file__).resolve().parents[1]


def dag(graph):
    return SimpleNamespace(block_order=list(graph), block_graph=graph)


class ScheduleTests(unittest.TestCase):
    def test_depth_prefers_long_chains_and_preserves_ties(self):
        plan = dag({"a": [], "b": [], "c": [], "d": ["c"], "e": ["c", "d"]})
        weights = dict.fromkeys(plan.block_order, 1)
        self.assertEqual(block_order(plan, "plan"), ("a", "b", "c", "d", "e"))
        self.assertEqual(block_order(plan, "depth"), ("c", "d", "a", "b", "e"))
        self.assertEqual(longest_chains(plan, weights)[1], ["c", "d", "e"])
        self.assertEqual(simulate(plan, weights, "plan", 2), 4)
        self.assertEqual(simulate(plan, weights, "depth", 2), 3)
        self.assertEqual(simulate(plan, weights, "depth", 1), 5)
        self.assertEqual(simulate(plan, weights, "plan", 8), 3)
        with self.assertRaises(MinerError):
            block_order(plan, "random")
        with self.assertRaises(MinerError):
            simulate(plan, weights, "plan", 0)

    def test_makespan_and_work_differ_on_a_diamond(self):
        plan = dag({"a": [], "b": ["a"], "c": ["a"], "d": ["a", "b", "c"]})
        weights = {"a": 2, "b": 1, "c": 5, "d": 2}
        costs, chain = longest_chains(plan, weights)
        self.assertEqual(costs["a"], 9)
        self.assertEqual(chain, ["a", "c", "d"])
        self.assertEqual(simulate(plan, weights, "depth", 2), 9)
        self.assertEqual(simulate(plan, weights, "plan", 1), 10)
        self.assertEqual(simulate(dag({}), {}, "depth", 2), 0)

    def test_depth_can_be_slower_than_plan(self):
        graph = {"long": [], "a": [], "b": [], "c": ["a"], "d": ["b"]}
        weights = {"long": 10, "a": 1, "b": 1, "c": 1, "d": 1}
        self.assertEqual(simulate(dag(graph), weights, "plan", 2), 10)
        self.assertEqual(simulate(dag(graph), weights, "depth", 2), 11)

    def test_replay_preserves_a_claim_and_resumes_after_input_failure(self):
        source = ROOT / "examples/odd-sum"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            proofs = root / "proofs"
            shutil.copytree(source / "proofs", proofs)
            run = Workspace.prepare(source, root / "run")
            manual = run.claim("author", block="recurrence")
            broken = proofs / "arithmetic.json"
            broken.write_text("{", encoding="utf-8")
            result = replay(run, proofs, False, keep_going=True, jobs=2, order="depth")
            self.assertEqual(result["claimed_blocks"], ["recurrence"])
            self.assertEqual(result["verification"]["status"], "not_run")
            self.assertEqual(list(result["failed_blocks"]), ["arithmetic"])
            self.assertEqual(manual, run.claim("author"))
            run.release(manual["block"], manual["token"], "return to queue")
            shutil.copyfile(source / "proofs" / broken.name, broken)
            result = replay(run, proofs, False, jobs=2, order="depth")
            self.assertEqual(result["verification"]["status"], "verified")
            self.assertEqual(result["completed_blocks"][-1], "induction")
            self.assertEqual(sorted(e["block"] for e in run.history() if e["outcome"] == "passed"),
                             sorted(run.plan.block_order))

    def test_archived_costs_are_lower_bounded_and_separated_from_observations(self):
        case = ROOT / "examples/erdos-733-profile"
        archive = ROOT / "verified/erdos-733-profile"
        report = schedule_report(case, archive, 2)
        self.assertEqual(report["manifest"], "passed")
        self.assertEqual(report["observed"]["peak_checks"], 2)
        simulation = report["simulation"]
        self.assertEqual(simulation["excluded_attempts"], 0)
        self.assertEqual(simulation["jobs"], 2)
        plan = Plan(case)
        path = simulation["critical_path"]
        for parent, child in zip(path, path[1:]):
            self.assertIn(parent, plan.block_graph[child])
        for duration in simulation["makespan_seconds"].values():
            self.assertGreaterEqual(duration, simulation["lower_bound_seconds"])
        with tempfile.TemporaryDirectory() as tmp:
            copy = Path(tmp) / "archive"
            shutil.copytree(archive, copy)
            history = copy / "history.json"
            history.write_text("[]", encoding="utf-8")
            with self.assertRaisesRegex(MinerError, "Manifest"):
                schedule_report(case, copy, 2)

    def test_unsealed_history_and_missing_or_corrupt_checks(self):
        case = ROOT / "examples/erdos-448"
        with tempfile.TemporaryDirectory() as tmp:
            archive = Path(tmp) / "archive"
            shutil.copytree(ROOT / "verified/erdos-448", archive)
            report = schedule_report(case, archive, 2)
            self.assertEqual(report["manifest"], "absent")
            path = archive / "history.json"
            old = load_json(path)
            retry = dict(old[0], outcome="rejected", check_seconds=5)
            save_json(path, [retry, *old])
            retried = schedule_report(case, archive, 2)
            self.assertEqual(retried["simulation"]["excluded_attempts"], 1)
            self.assertEqual(retried["simulation"]["makespan_seconds"],
                             report["simulation"]["makespan_seconds"])
            self.assertEqual(retried["observed"]["attempts"], len(old) + 1)
            for duration in (-1, None, "zero", True, float("nan"), float("inf")):
                with self.subTest(duration=duration):
                    save_json(path, [dict(old[0], check_seconds=duration), *old[1:]])
                    with self.assertRaisesRegex(MinerError, "check_seconds"):
                        schedule_report(case, archive, 2)
            save_json(path, old[1:])
            with self.assertRaisesRegex(MinerError, "incomplete"):
                schedule_report(case, archive, 2)
            path.unlink()
            with self.assertRaisesRegex(MinerError, "history.json"):
                schedule_report(case, archive, 2)
