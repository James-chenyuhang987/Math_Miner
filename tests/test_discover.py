import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from math_miner import lean
from math_miner.__main__ import replay
from math_miner.discover import discover, with_prerequisites
from math_miner.plan import MinerError, Plan, load_json, save_json
from math_miner.trace import trace_run
from math_miner.workspace import Workspace, checksum

EXAMPLE = Path(__file__).resolve().parents[1] / "examples/odd-sum"


class DiscoveryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.base = Workspace.prepare(EXAMPLE, Path(tmp.name) / "base")

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name) / "revised"
        self.proofs = self.out.parent / "proofs"
        shutil.copytree(EXAMPLE / "proofs", self.proofs)

    def test_find_forward_reference_recheck_and_replay(self):
        run = self.base
        pending = run.status()
        before = checksum(run.root / "snapshot.json")
        self.assertLess(run.plan.declaration_order.index("sum-recurrence"),
                        run.plan.declaration_order.index("square-expansion"))
        term = """by
  have h := MathMinerDemo.square_step n
  exact congrArg (fun _ => MathMinerDemo.oddSum n + (2*n+1)) h"""
        save_json(self.proofs / "recurrence.json", {"sum-recurrence": term})
        result = discover(run, self.proofs, self.out)
        self.assertEqual(result["verification"], "not_run")
        self.assertEqual(result["candidate_compilation"], "passed")
        self.assertEqual(result["add_requires"], {"sum-recurrence": ["square-expansion"]})
        self.assertEqual(result["changed_blocks"], {"recurrence": ["arithmetic"]})
        self.assertEqual(result["trace"]["status"], "matched")
        self.assertEqual(run.status(), pending)
        self.assertEqual(checksum(run.root / "snapshot.json"), before)
        self.assertFalse((run.project / "Solution.lean").exists())
        fresh = Workspace(self.out)
        self.assertEqual(fresh.plan.case["nodes"], run.plan.case["nodes"])
        self.assertEqual(fresh.plan.target_declarations, run.plan.target_declarations)
        self.assertEqual(fresh.history(), [])
        self.assertFalse(list(self.out.glob("verification-*.json")))
        self.assertNotIn("axiom ", (fresh.project / "Challenge.lean").read_text())
        self.assertNotIn("_mm_probe_", (fresh.project / "Challenge.lean").read_text())
        self.assertEqual(load_json(self.out / "discovery.json")["add_requires"], result["add_requires"])
        receipt = replay(fresh, self.proofs, False)["verification"]
        self.assertEqual(result["candidate_sha256"], receipt["solution_sha256"])
        self.assertEqual(trace_run(fresh)["dependencies"], result["trace"]["dependencies"])
        self.assertEqual(discover(fresh, self.proofs)["add_requires"], {})
        with self.assertRaisesRegex(MinerError, "already exists"):
            discover(run, self.proofs, self.out)

    def test_no_queue_for_missing_terms_or_circular_proof(self):
        path = self.proofs / "arithmetic.json"
        for term in ("", "by sorry", "MathMinerDemo.square_step n", "by trivial"):
            with self.subTest(term=term):
                save_json(path, {"square-expansion": term})
                with self.assertRaises(MinerError) as exc:
                    discover(self.base, self.proofs, self.out)
                if term.startswith("MathMinerDemo"):
                    self.assertIn("Cycle", str(exc.exception))
                self.assertFalse(self.out.exists())
        save_json(path, {"wrong-id": "rfl"})
        with self.assertRaisesRegex(MinerError, "Incorrect proof"):
            discover(self.base, self.proofs, self.out)
        self.assertEqual(self.base.history(), [])

    def test_review_unreachable_and_detect_changed_proof(self):
        path = self.proofs / "arithmetic.json"
        term = load_json(path)["square-expansion"].replace("MathMinerDemo.mul_add", "Nat.mul_add")
        save_json(path, {"square-expansion": term})
        result = discover(self.base, self.proofs)
        self.assertEqual(result["trace"]["unreachable"], ["mul-add"])
        with self.assertRaisesRegex(MinerError, "Unreachable"):
            discover(self.base, self.proofs, self.out)
        check = lean.check_lean_source

        def drift(root, source):
            result = check(root, source)
            save_json(path, {"square-expansion": "by sorry"})
            return result

        with patch("math_miner.discover.lean.check_lean_source", side_effect=drift):
            with self.assertRaisesRegex(MinerError, "inputs changed"):
                discover(self.base, self.proofs, self.out)
        self.assertFalse(self.out.exists())

    def test_graph_conflicts_and_tampered_second_pass(self):
        plan = Plan(EXAMPLE)
        with self.assertRaisesRegex(MinerError, "Cycle"):
            with_prerequisites(plan, {"square-expansion": ["sum-formula"]})
        check = lean.check_lean_source

        def changed(root, source):
            if "_mm_probe_" not in source:
                source = source.replace("MathMinerDemo.mul_add", "Nat.mul_add", 1)
            return check(root, source)

        with patch("math_miner.discover.lean.check_lean_source", side_effect=changed):
            with self.assertRaisesRegex(MinerError, "changed after removing"):
                discover(self.base, self.proofs, self.out)
        self.assertFalse(self.out.exists())
