import copy
import shutil
import tempfile
import unittest
from pathlib import Path

from math_miner.__main__ import replay
from math_miner.plan import MinerError, Plan, load_json, save_json
from math_miner.seed import compatible_modules
from math_miner.workspace import Workspace


EXAMPLE = Path(__file__).resolve().parents[1] / "examples/odd-sum"


class BuildReuseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.base = Path(tmp.name).resolve()
        cls.case = cls.base / "case"
        shutil.copytree(EXAMPLE, cls.case)
        data = load_json(cls.case / "case.json")
        data["lean"]["modules"] = ["Demo.Base", "Demo.Nested", "Demo.Independent"]
        save_json(cls.case / "case.json", data)
        (cls.case / "Demo").mkdir()
        (cls.case / "Demo/Base.lean").write_text("def baseValue : Nat := 7\n")
        (cls.case / "Demo/Nested.lean").write_text("import Demo.Base\ndef nestedValue := baseValue + 1\n")
        (cls.case / "Demo/Independent.lean").write_text("def anotherValue : Nat := 4\n")
        foundation = cls.case / "foundation.lean"
        foundation.write_text("import Demo.Nested\nimport Demo.Independent\n" + foundation.read_text())
        cls.cold = Workspace.prepare(cls.case, cls.base / "cold")
        cls.index = load_json(cls.cold.root / "build-seed.json")

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=self.base)
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)

    def test_transitive_import_invalidation_and_fresh_solution(self):
        case = self.folder / "case"
        shutil.copytree(self.case, case)
        (case / "Demo/Base.lean").write_text("def baseValue : Nat := 9\n")
        warm = Workspace.prepare(case, self.folder / "warm", reuse_build=self.cold.root)
        result = load_json(warm.root / "build-reuse.json")
        self.assertEqual(result["copied"], ["Demo.Independent"])
        self.assertEqual(result["skipped"], {
            "Demo.Base": "source_changed",
            "Demo.Nested": "dependency_changed",
            "Foundation": "dependency_changed",
        })
        self.assertFalse((warm.project / "Solution.lean").exists())
        from math_miner.lean import check_lean_source
        check_lean_source(warm.project, "import Foundation\nexample : nestedValue = 10 := rfl\n")
        self.assertEqual(replay(warm, case / "proofs", False)["verification"]["status"], "verified")

    def test_same_inputs_copy_support_only_and_chain_across_runs(self):
        plan = Plan(self.case)
        for name in ("Challenge", "Reuse", "TargetSpec", "Solution"):
            self.assertNotIn(name, self.index["modules"])
        previous = self.cold
        for target in ("second", "third"):
            warm = Workspace.prepare(self.case, self.folder / target, reuse_build=previous.root)
            result = load_json(warm.root / "build-reuse.json")
            self.assertEqual(set(result["copied"]), {"Foundation", *plan.modules})
            self.assertEqual(result["copied"], result["unchanged_artifacts"])
            self.assertEqual(result["skipped"], {})
            self.assertGreater(result["bytes"], 0)
            self.assertFalse((warm.project / ".lake/build/lib/lean/Solution.olean").exists())
            previous = warm

    def test_bad_hash_is_a_cache_miss_and_incompatible_inputs_are_rejected(self):
        project = self.cold.project
        plan = self.cold.plan
        index = copy.deepcopy(self.index)
        index["modules"]["Demo.Base"]["files"]["lib/lean/Demo/Base.olean"] = "0"*64
        selected, reasons = compatible_modules(project, plan, project, index)
        self.assertEqual(list(selected), ["Demo.Independent"])
        self.assertEqual(reasons["Demo.Base"], "artifact_changed")
        self.assertEqual(reasons["Demo.Nested"], "dependency_changed")
        index["modules"]["Demo.Base"]["files"]["../../Solution.olean"] = "0"*64
        with self.assertRaisesRegex(MinerError, "file list"):
            compatible_modules(project, plan, project, index)
        for key in ("toolchain", "architecture", "system", "packages", "version"):
            incompatible = copy.deepcopy(self.index)
            incompatible["environment"][key] = "different"
            with self.assertRaisesRegex(MinerError, "Incompatible"):
                compatible_modules(project, plan, project, incompatible)

    def test_build_index_is_part_of_the_frozen_snapshot(self):
        altered = self.folder / "tampered"
        shutil.copytree(self.cold.root, altered)
        save_json(altered / "build-seed.json", {})
        with self.assertRaisesRegex(MinerError, "Prepared input changed"):
            Workspace.prepare(self.case, self.folder / "result", reuse_build=altered)
        self.assertFalse((self.folder / "result").exists())
