import json
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from math_miner import archive
from math_miner.__main__ import replay
from math_miner.archive import build_import, validate_import
from math_miner.plan import MinerError, Plan, load_json, save_json
from math_miner.sources import fetch_sources, sha
from math_miner.trace import describe, trace_run
from math_miner.workspace import Workspace
from scripts.benchmark_imports import compare

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/odd-sum"


class ImportTraceTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.case = self.root / "examples" / "demo"
        self.new = self.case.parent / "extension"
        self.archive = self.root / "verified" / "demo"
        self.archive.mkdir(parents=True)
        for destination in (self.case, self.new):
            shutil.copytree(EXAMPLE, destination)
        self.spec = dict(case="demo", declarations=["square-expansion"],
                         sha256="a"*64, solution_sha256="b"*64)

    @staticmethod
    def configure(case, modules):
        data = load_json(case / "case.json")
        data["lean"]["verified_modules"] = modules
        save_json(case / "case.json", data)

    def partition_source(self):
        """Use a verified leaf, isolated so a test can change its receipt."""
        name = "partition-growth"
        source = self.case.parent / name
        release = self.archive.parent / name
        shutil.copytree(ROOT / "examples" / name, source)
        shutil.copytree(ROOT / "verified" / name, release)
        data = load_json(self.new / "case.json")
        data["lean"]["mathlib"] = load_json(source / "case.json")["lean"]["mathlib"]
        save_json(self.new / "case.json", data)
        return source, release

    def test_shared_upstreams_are_checked_once_per_plan_across_levels(self):
        case = ROOT / "examples/erdos-733-dense"
        with patch.object(archive, "_check_archive", wraps=archive._check_archive) as checked:
            first = Plan(case)
            sources = sorted(spec["case"] for spec in first.verified_modules.values())
            self.assertEqual(len(sources), 10)
            self.assertEqual(sorted(call.args[0].root.name for call in checked.call_args_list), sources)
            second = Plan(case)
            self.assertEqual(checked.call_count, 2 * len(sources))
        self.assertEqual(first.generated_modules, second.generated_modules)

    def test_benchmark_compares_generated_bytes_and_restores_resolver(self):
        resolver = archive.resolve_import
        checks = archive._check_archive
        runs = compare(ROOT / "examples/erdos-733-degree-two", 2)
        self.assertEqual(runs["per_edge"]["archives"], 35)
        self.assertEqual(runs["per_load"]["archives"], 6)
        self.assertEqual(runs["per_edge"]["generated_sha256"], runs["per_load"]["generated_sha256"])
        self.assertIs(archive.resolve_import, resolver)
        self.assertIs(archive._check_archive, checks)

    def test_shared_imports_keep_declaration_selection_and_order(self):
        source, release = self.partition_source()
        specs, expected = {}, {}
        for name, ids in (("Zero", ["p-zero"]), ("Positive", ["one-le"]),
                          ("Both", ["p-zero", "one-le"]), ("Reverse", ["one-le", "p-zero"])):
            specs[name], expected[Path(name + ".lean")] = build_import(source, release, ids)
        self.configure(self.new, specs)
        self.assertNotEqual(expected[Path("Zero.lean")], expected[Path("Positive.lean")])
        self.assertEqual(Plan(self.new).generated_modules, expected)

    def test_repeated_import_validates_each_pin_and_reopens_receipt(self):
        source, release = self.partition_source()
        spec, _ = build_import(source, release, ["one-le"])
        for key in ("sha256", "solution_sha256"):
            self.configure(self.new, {"First": spec, "Second": {**spec, key: "0"*64}})
            with self.subTest(key=key), patch.object(
                    archive, "_check_archive", wraps=archive._check_archive) as checked:
                with self.assertRaisesRegex(MinerError, "verified import"):
                    Plan(self.new)
                self.assertEqual(checked.call_count, 1)
        self.configure(self.new, {"First": spec, "Second": spec})
        Plan(self.new)
        receipt = release / "receipt.json"
        save_json(receipt, {**load_json(receipt), "status": "failed"})
        with self.assertRaisesRegex(MinerError, "receipt.status"):
            Plan(self.new)

    def test_derived_module_is_sliced_frozen_and_rechecked(self):
        run = Workspace.prepare(self.case, self.root / "prior")
        result = replay(run, self.case / "proofs", False)
        trace = trace_run(run)
        self.assertEqual(trace["status"], "matched")
        self.assertEqual(trace["edges"], 3)
        self.assertEqual(trace["solution_sha256"], result["verification"]["solution_sha256"])
        shutil.copyfile(run.project / "Solution.lean", self.archive / "Solution.lean")
        save_json(self.archive / "receipt.json", result["verification"])
        spec, code = build_import(self.case, self.archive, ["square-expansion"])
        self.assertIn(b"theorem MathMinerDemo.mul_add", code)
        self.assertIn(b"theorem MathMinerDemo.square_step", code)
        self.assertNotIn(b"odd_sum_eq_square", code)
        self.assertNotIn(b"odd_sum_succ", code)
        for key in ("sha256", "solution_sha256"):
            self.configure(self.new, {"Prior": {**spec, key: "0"*64}})
            with self.assertRaisesRegex(MinerError, "verified import"):
                Plan(self.new)
        with self.assertRaisesRegex(MinerError, "Unknown declarations"):
            build_import(self.case, self.archive, ["unknown"])
        data = load_json(self.new / "case.json")
        subst = lambda text: text.replace("MathMinerDemo.", "Extension.")
        data = json.loads(subst(json.dumps(data)))
        data["lean"]["verified_modules"] = {"Prior": spec}
        save_json(self.new / "case.json", data)
        foundation = self.new / "foundation.lean"
        foundation.write_text("import Prior\n" + subst(foundation.read_text()))
        for f in (self.new / "proofs").glob("*.json"):
            f.write_text(subst(f.read_text()))
        save_json(self.new / "proofs/arithmetic.json",
                  {"square-expansion": "MathMinerDemo.square_step n"})
        second = Workspace.prepare(self.new, self.root / "second")
        self.assertEqual((second.project / "Prior.lean").read_bytes(), code)
        (self.archive / "Solution.lean").write_text("tampered")
        with self.assertRaisesRegex(MinerError, "regenerated"):
            Plan(self.new)
        self.case.rename(self.case.parent / "archived")
        result = replay(Workspace(second.root), self.new / "proofs", False)
        self.assertEqual(result["verification"]["status"], "verified")
        (second.root / "input/Prior.lean").write_bytes(code + b"\n")
        with self.assertRaisesRegex(MinerError, "input changed"):
            Workspace(second.root)

    def test_cycles_shadowing_and_versions(self):
        self.configure(self.new, {"Prior": self.spec})
        self.configure(self.case, {"Again": dict(self.spec, case="extension")})
        with self.assertRaisesRegex(MinerError, "Cycle in verified"):
            Plan(self.new)
        self.configure(self.new, {"Prior": dict(self.spec, case="extension")})
        with self.assertRaisesRegex(MinerError, "distinct sibling"):
            Plan(self.new)
        data = load_json(self.case / "case.json")
        data["lean"]["mathlib"] = "a"*40
        save_json(self.case / "case.json", data)
        self.configure(self.new, {"Prior": self.spec})
        with self.assertRaisesRegex(MinerError, "Incompatible mathlib"):
            Plan(self.new)
        (self.new / "Prior.lean").write_text("import Lean\n")
        with self.assertRaisesRegex(MinerError, "shadows"):
            Plan(self.new)
        self.configure(self.new, {"aUdit": self.spec})
        with self.assertRaisesRegex(MinerError, "Conflicting"):
            Plan(self.new)
        for change in ({"sha256": "g"*64}, {"solution_sha256": False}, {"case": "../demo"},
                       {"declarations": []}, {"declarations": ["x","x"]}, {"extra": "ignored"}):
            with self.subTest(change=change), self.assertRaises(MinerError):
                validate_import({**self.spec, **change})

    def test_trace_finds_undeclared_intra_block_use_and_unused_reuse(self):
        data = load_json(self.case / "case.json")
        # The two helpers are placed in one block. A proof can use a sibling
        # even when no corresponding edge exists in case.json.
        data["lean"]["blocks"][:2] = [
            dict(id="helpers", declarations=["sum-recurrence", "square-expansion"])]
        data["lean"]["declarations"][0]["reuse_from"] = "Nat.add_mul"
        save_json(self.case / "case.json", data)
        f = self.case / "proofs"
        save_json(f / "helpers.json", {"sum-recurrence": "rfl",
            "square-expansion": "by\n  have h := MathMinerDemo.odd_sum_succ n\n"
            "  rw [← Nat.add_zero (n + 1)]\n"
            "  have aux : MathMinerDemo.oddSum (n + 1) = MathMinerDemo.oddSum n + (2*n+1) := h\n"
            "  exact (fun _ : MathMinerDemo.oddSum (n+1) = _ => by simp only "
            "[Nat.add_zero, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega) aux"})
        run = Workspace.prepare(self.case, self.root / "check")
        with self.assertRaisesRegex(MinerError, "no verified proof"):
            trace_run(run)
        replay(run, f, False)
        trace = trace_run(run)
        self.assertEqual(trace["status"], "review")
        self.assertEqual(trace["unplanned"], {"square-expansion": ["sum-recurrence"]})
        self.assertEqual(trace["unconfirmed_reuse"], {"mul-add": "Nat.add_mul"})
        self.assertEqual(trace["unreachable"], ["mul-add"])
        with self.assertRaisesRegex(MinerError, "complete"):
            describe(run.plan, "")

    def test_separate_source_repository_and_path(self):
        data = load_json(self.case / "case.json")
        data["lean"]["module_lock"] = "sources.lock.json"
        save_json(self.case / "case.json", data)
        raw = b"import Lean\n"
        origin = dict(repo="third/fork", revision="e"*40, path="proofs/Name.A.B.lean")
        lock = dict(version=1, repo="main/package", revision="a"*40, prefix="src")
        entry = dict(name="Custom", upstream_sha256=sha(raw), sha256=sha(raw))
        def write(**updates):
            save_json(self.case / "sources.lock.json", dict(lock, modules=[{**entry, **updates}]))
        write(origin=origin)
        with patch("math_miner.sources.download", return_value=raw) as mocked:
            result = fetch_sources(self.case)
            self.assertEqual(result["overrides"], [origin])
            self.assertEqual(Plan(self.case).summary()["locked_sources"]["overrides"], [origin])
            mocked.assert_called_once_with("https://raw.githubusercontent.com/third/fork/"
                                           + "e"*40 + "/proofs/Name.A.B.lean")
        for bad in (dict(path="../file.lean"), dict(origin=dict(origin, path="bad%2fpath.lean")),
                    dict(origin=dict(origin, revision="latest")), dict(origin=None),
                    dict(origin=origin, path="another.lean")):
            write(**bad)
            with self.subTest(bad=bad), self.assertRaises(MinerError):
                fetch_sources(self.case)
