import copy
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from math_miner.__main__ import replay
from math_miner.plan import MinerError, Plan, load_json
from math_miner.revision import carry_proofs
from math_miner.split import refined_plan, split_run
from math_miner.trace import trace_run
from math_miner.workspace import Workspace, checksum

EXAMPLE = Path(__file__).resolve().parents[1] / "examples/odd-sum"


class SplitTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.proposal = load_json(EXAMPLE / "split.json")

    def test_parent_sink_and_ancestor_restrictions(self):
        plan = Plan(EXAMPLE)
        revised = refined_plan(plan, self.proposal)
        self.assertEqual(revised.target_declarations, plan.target_declarations)
        self.assertEqual(len(plan.blocks), 3)
        self.assertEqual(len(revised.blocks), 5)
        for props in (dict(parent="mul-add"), dict(parent="unknown"), dict(uses=[]),
                      dict(uses=["sum-products"]), dict(helpers=[]), dict(targets=["other"])):
            with self.subTest(props=props), self.assertRaises(MinerError):
                refined_plan(plan, {**self.proposal, **props})
        for deps in (["expand-product"], ["sum-formula"], ["sum-recurrence"], ["missing"]):
            broken = copy.deepcopy(self.proposal)
            broken["helpers"][0]["requires"] = deps
            with self.subTest(deps=deps), self.assertRaises(MinerError):
                refined_plan(plan, broken)

    def test_invalid_composition_never_publishes_a_run(self):
        run = Workspace.prepare(EXAMPLE, self.root / "original")
        out = self.root / "revision"
        original = run.status()
        for body in ("by sorry", "rfl", "by simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega"):
            with self.subTest(body=body), self.assertRaises(MinerError):
                split_run(run, {**self.proposal, "proof": body}, out)
            self.assertFalse(out.exists())
        same = copy.deepcopy(self.proposal)
        same["helpers"][0]["signature"] = run.plan.declarations["square-expansion"]["signature"]
        same["proof"] = "MathMinerDemo.expand_product n"
        with self.assertRaisesRegex(MinerError, "restates"):
            split_run(run, same, out)
        self.assertEqual(original, run.status())
        self.assertFalse(out.exists())

        def drift(*_):
            path = run.root / "snapshot.json"
            path.write_text(path.read_text() + "\n")
        with patch("math_miner.split.lean.check_lean_source", side_effect=drift):
            with self.assertRaisesRegex(MinerError, "snapshot changed"):
                split_run(run, self.proposal, out)
        self.assertFalse(out.exists())

    def test_conditional_split_then_carry_and_replay(self):
        base = Workspace.prepare(EXAMPLE, self.root / "base")
        old = replay(base, EXAMPLE / "proofs", False)
        snapshot = checksum(base.root / "snapshot.json")
        destination = self.root / "revision"
        change = split_run(base, self.proposal, destination)
        self.assertEqual(change["verification"], "not_run")
        fresh = Workspace(destination)
        self.assertEqual(fresh.history(), [])
        self.assertNotIn("axiom ", (fresh.project / "Challenge.lean").read_text())
        self.assertEqual(fresh.plan.target_declarations, base.plan.target_declarations)
        report = carry_proofs(fresh, base.root)
        self.assertEqual(report["blocks"]["recurrence"]["state"], "reverified")
        self.assertEqual(report["blocks"]["arithmetic"]["state"], "declarations_changed")
        with self.assertRaisesRegex(MinerError, "Overlay"):
            replay(fresh, EXAMPLE / "proofs", False, overlay=self.root / "missing")
        revision = replay(fresh, EXAMPLE / "proofs", False, jobs=2, overlay=EXAMPLE / "split-proof")
        self.assertEqual(revision["verification"]["status"], "verified")
        self.assertNotEqual(revision["verification"]["solution_sha256"], old["verification"]["solution_sha256"])
        self.assertEqual(trace_run(fresh)["status"], "matched")
        self.assertEqual(snapshot, checksum(base.root / "snapshot.json"))
        self.assertEqual(len(base.history()), 3)
        self.assertEqual(len(fresh.history()), 5)
        self.assertEqual(old["verification"]["solution_sha256"], checksum(base.project / "Solution.lean"))
