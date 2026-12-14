import json
import shutil
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from math_miner.__main__ import replay
from math_miner.paper import init_blueprint
from math_miner.plan import MinerError, PaperPlan, Plan, load_json, read_plan, save_json
from math_miner.revision import carry_proofs
from math_miner.workspace import Workspace


EXAMPLE = Path(__file__).resolve().parents[1] / "examples" / "odd-sum"


class PlanTests(unittest.TestCase):
    def test_paper_draft_keeps_source_lines_without_a_lean_plan(self):
        with tempfile.TemporaryDirectory() as directory:
            case = Path(directory) / "draft"
            init_blueprint(case, EXAMPLE / "source.md", "odd-sum", "The sum is a square.",
                           lines=(9, 11), locator="Example proof")
            plan = read_plan(case)
            self.assertIsInstance(plan, PaperPlan)
            self.assertEqual(plan.sources["paper"]["original_lines"], [9, 11])
            self.assertEqual(len(plan.excerpt("odd-sum").splitlines()), 3)
            self.assertIn("odd-sum", plan.summary()["open_gaps"])
            self.assertIn("flowchart", plan.proof_graph())
            with self.assertRaisesRegex(MinerError, "Lean declarations"):
                Plan(case)

    def test_paper_and_block_dependencies_are_distinct(self):
        plan = Plan(EXAMPLE)
        self.assertEqual(plan.paper_graph["odd-sum"], ["sum-def", "unfold-sum", "square-step"])
        self.assertEqual(plan.block_graph["induction"], ["arithmetic", "recurrence"])
        self.assertIn("mul-add", plan.reused)
        self.assertNotIn("mul-add", plan.owners)

    def test_cycles_and_gap_propagation(self):
        with tempfile.TemporaryDirectory() as directory:
            case = Path(directory) / "case"
            shutil.copytree(EXAMPLE, case)
            data = load_json(case / "case.json")
            data["nodes"][0]["gaps"] = ["Check the initial condition."]
            save_json(case / "case.json", data)
            plan = Plan(case)
            self.assertEqual(plan.block_gaps["recurrence"], ["sum-def"])
            self.assertEqual(plan.block_gaps["induction"], ["sum-def"])
            self.assertEqual(plan.block_gaps["arithmetic"], [])

            data["nodes"][0]["proof_dependencies"] = ["odd-sum"]
            save_json(case / "case.json", data)
            with self.assertRaisesRegex(MinerError, "Cycle in paper node dependencies"):
                Plan(case)


@unittest.skipUnless(shutil.which("lake"), "requires Lake and the example's pinned Lean toolchain")
class WorkflowTests(unittest.TestCase):
    def test_target_contract_rejects_a_weaker_signature_before_queue_creation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            case = root / "case"
            shutil.copytree(EXAMPLE, case)
            path = case / "case.json"
            data = load_json(path)
            data["lean"]["target_contract"] = {
                "file": "target.lean",
                "statements": {"sum-formula": {"scope": "exact", "spec": "Trusted.oddSum"}},
            }
            save_json(path, data)
            spec = case / "target.lean"
            spec.write_text("def Trusted.oddSum : Prop := True\n", encoding="utf-8")
            with self.assertRaisesRegex(MinerError, "Target contract mismatch"):
                Workspace.prepare(case, root / "run")
            self.assertFalse((root / "run").exists())
            spec.write_text("import Challenge\ndef Trusted.oddSum : Prop := True\n", encoding="utf-8")
            with self.assertRaisesRegex(MinerError, "TargetSpec must be independent of Challenge"):
                Workspace.prepare(case, root / "run")
            spec.write_text(
                "import Foundation\ndef Trusted.oddSum : Prop := "
                "∀ n : Nat, MathMinerDemo.oddSum n = n * n\n",
                encoding="utf-8",
            )
            run = Workspace.prepare(case, root / "run")
            self.assertEqual(run.status()["target_contract"], "checked")
            while claim := run.claim("test"):
                run.submit(claim["block"], claim["token"],
                           load_json(case / "proofs" / f"{claim['block']}.json"))
            receipt = run.verify()
            self.assertEqual(receipt["checks"]["target_contract"], "passed")
            self.assertEqual(receipt["checks"]["comparator"], "not_run")

    def test_revision_carries_only_unchanged_proofs_through_lean(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            case = root / "case"
            shutil.copytree(EXAMPLE, case)
            previous = Workspace.prepare(case, root / "previous")
            replay(previous, case / "proofs", False)
            data = load_json(case / "case.json")
            arithmetic = next(d for d in data["lean"]["declarations"] if d["id"] == "square-expansion")
            arithmetic["signature"] = "(_ : True) " + arithmetic["signature"]
            save_json(case / "case.json", data)
            run = Workspace.prepare(case, root / "revision")
            result = carry_proofs(run, previous.root)
            self.assertEqual(result["blocks"]["recurrence"]["state"], "reverified")
            self.assertEqual(result["blocks"]["arithmetic"]["state"], "declarations_changed")
            self.assertEqual(result["blocks"]["induction"]["declarations"], ["square-expansion"])
            self.assertEqual(run.history("recurrence")[0]["outcome"], "passed")
            self.assertEqual(previous.status()["blocks"]["induction"]["state"], "verified")

    def test_shared_lean_module_is_frozen_with_the_case(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "source-case"
            case = root / "consumer-case"
            shutil.copytree(EXAMPLE, source)
            shutil.copytree(EXAMPLE, case)
            module = source / "Shared.lean"
            code = "theorem shared_example : True := trivial\n"
            module.write_text(code, encoding="utf-8")
            data = load_json(case / "case.json")
            data["lean"]["modules"] = ["Shared"]
            data["lean"]["shared_modules"] = {"Shared": "source-case"}
            save_json(case / "case.json", data)
            foundation = case / data["lean"]["foundation"]
            foundation.write_text("import Shared\n" + foundation.read_text(), encoding="utf-8")

            run = Workspace.prepare(case, root / "run")
            module.unlink()
            self.assertEqual(Workspace(run.root).status(), run.status())
            self.assertEqual((run.root / "input" / "Shared.lean").read_text(), code)
            self.assertEqual((run.project / "Shared.lean").read_text(), code)

    def test_rechecking_an_upstream_block_includes_its_own_prerequisites(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            case = root / "case"
            shutil.copytree(EXAMPLE, case)
            data = load_json(case / "case.json")
            target = data["nodes"][-1]
            target["statement_dependencies"] = target["proof_dependencies"] = []
            data["nodes"] = [target]
            data["lean"]["declarations"] = [
                {"id": name, "node": target["id"], "name": f"MathMinerDemo.{name}",
                 "signature": ": True", "coverage": "new", "requires": prerequisites}
                for name, prerequisites in (
                    ("base", []), ("shared", []), ("sibling", ["base"]), ("answer", ["shared"])
                )
            ]
            data["lean"]["blocks"] = [
                {"id": "base", "declarations": ["base"]},
                {"id": "bundle", "declarations": ["shared", "sibling"]},
                {"id": "answer", "declarations": ["answer"]},
            ]
            save_json(case / "case.json", data)
            run = Workspace.prepare(case, root / "run")
            self.assertEqual(run.plan.block_graph["answer"], ["bundle"])
            for block, proof in (
                ("base", {"base": "trivial"}),
                ("bundle", {"shared": "trivial", "sibling": "MathMinerDemo.base"}),
                ("answer", {"answer": "MathMinerDemo.shared"}),
            ):
                claim = run.claim("worker")
                self.assertEqual(claim["block"], block)
                self.assertEqual(run.submit(block, claim["token"], proof)["state"], "verified")

    def test_concurrent_claims_placeholders_and_final_verification(self):
        with tempfile.TemporaryDirectory(prefix="math miner test ") as directory:
            run = Workspace.prepare(EXAMPLE, Path(directory) / "run")
            with self.assertRaisesRegex(MinerError, "Blocks still unverified"):
                run.verify()
            with self.assertRaisesRegex(MinerError, "Cannot read proof for arithmetic"):
                replay(run, Path(directory) / "missing-proofs", False)
            self.assertEqual(run.status()["blocks"]["arithmetic"]["state"], "ready")

            with ThreadPoolExecutor(max_workers=2) as pool:
                claims = list(pool.map(run.claim, ("alpha", "beta")))
            assigned = {claim["block"]: claim for claim in claims}
            self.assertEqual(set(assigned), {"arithmetic", "recurrence"})
            self.assertIsNone(run.claim("gamma"))
            self.assertEqual(run.claim("alpha"), claims[0])

            bad = assigned["arithmetic"]
            with self.assertRaisesRegex(MinerError, "unpermitted axiom: sorryAx"):
                run.submit("arithmetic", bad["token"], {"square-expansion": "by sorry"})
            self.assertIn("sorryAx", run.status()["blocks"]["arithmetic"]["diagnostics"])
            self.assertEqual(run.status()["blocks"]["induction"]["state"], "blocked")

            old = assigned["recurrence"]
            run.release("recurrence", old["token"], "worker exited")
            assigned["recurrence"] = run.claim("gamma")
            with self.assertRaisesRegex(MinerError, "No active claim"):
                run.submit("recurrence", old["token"], {"sum-recurrence": "rfl"})

            def complete(claim):
                block = claim["block"]
                terms = load_json(EXAMPLE / "proofs" / f"{block}.json")
                return run.submit(block, claim["token"], terms)

            with ThreadPoolExecutor(max_workers=2) as pool:
                list(pool.map(complete, assigned.values()))
            complete(run.claim("delta"))
            receipt = run.verify()
            self.assertEqual(receipt["method"], "lean-kernel-and-axiom-audit")
            self.assertEqual(receipt["targets"], ["MathMinerDemo.odd_sum_eq_square"])
            self.assertNotIn("sorry", (run.project / "Solution.lean").read_text(encoding="utf-8"))
            attempts = run.history("arithmetic")
            self.assertEqual([(a["phase"], a["outcome"]) for a in attempts],
                             [("input", "failed"), ("lean", "failed"), ("lean", "passed")])
            self.assertIn("sorryAx", attempts[1]["diagnostics"])
            self.assertGreater(attempts[2]["check_seconds"], 0)
            self.assertEqual(attempts[2]["paper_nodes"], ["square-step"])
            packet = run.root / "tasks" / "induction"
            self.assertNotIn("### square-step", (packet / "README.md").read_text())
            self.assertIn("### square-step", (packet / "context.md").read_text())

            (run.project / "Challenge.lean").write_text("theorem changed : True := trivial", encoding="utf-8")
            with self.assertRaisesRegex(MinerError, "Prepared input changed"):
                Workspace(run.root)


if __name__ == "__main__":
    unittest.main()
