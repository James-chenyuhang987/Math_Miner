import shutil
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from math_miner.__main__ import replay
from math_miner.archive import check_archive
from math_miner.plan import MinerError, load_json, save_json
from math_miner.release import (
    export_archive, public_history, replay_groups, replay_imports, replay_modules, timing,
)
from math_miner.workspace import Workspace, checksum


ROOT = Path(__file__).resolve().parents[1]


class ModuleGroupTests(unittest.TestCase):
    def test_component_prefixes_form_indivisible_groups_even_when_parent_is_last(self):
        names = ["A.X", "B", "C", "A.Y.Z", "A.Y", "A", "AB", "A.W", "Other.Top.Q"]
        groups = list(replay_groups(names))
        self.assertEqual(groups[0], (["A"], ["A.X", "A.Y.Z", "A.Y", "A", "A.W"]))
        self.assertEqual(groups[1], (["B", "C", "AB", "Other.Top.Q"], ["B", "C", "AB", "Other.Top.Q"]))
        self.assertCountEqual([name for _, group in groups for name in group], names)
        self.assertEqual(list(replay_groups([])), [])

    def test_leanchecker_must_report_each_registered_child_exactly_once(self):
        names = ["Solution", "A", "A.B", "A.C"]
        run = SimpleNamespace(project=Path("project"), plan=None)
        with patch("math_miner.release.project_modules", return_value=names), patch(
                "math_miner.release.lean.run_lake") as lake:
            for received in (names[::-1], names[:-1], names + ["A.B"], names + ["A.D"]):
                output = "".join(f"replaying {name}\n" for name in received)
                lake.return_value = output
                if received == names[::-1]:
                    self.assertEqual(replay_modules(run), output)
                    lake.assert_called_once_with(run.project, "env", "leanchecker", "--verbose",
                                                 "Solution", "A", timeout=300)
                else:
                    with self.subTest(received=received), self.assertRaisesRegex(MinerError, "Incomplete"):
                        replay_modules(run)


class ReleaseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.base = Path(tmp.name)
        cls.case = cls.base / "case"
        shutil.copytree(ROOT / "examples/odd-sum", cls.case)
        cls.workspace = Workspace.prepare(cls.case, cls.base / "run")
        claim = cls.workspace.claim("private-identity")
        cls.workspace.release(claim["block"], claim["token"], "sensitive note")
        replay(cls.workspace, cls.case / "proofs", False)
        cls.archive = cls.base / "archive"
        cls.result = export_archive(cls.case, cls.workspace.root, cls.archive, leanchecker=True)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=self.base)
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name) / "out"

    def test_checked_export_rejects_overwrite_and_hides_private_text(self):
        self.assertEqual(self.result["replayed_modules"], 3)
        self.assertEqual(self.result["dependencies"], "matched")
        self.assertEqual(self.result["attempts"], 4)
        data = (self.archive / "history.json").read_text()
        for private in ("sensitive note", "private-identity", "diagnostics", str(self.base)):
            self.assertNotIn(private, data)
        self.assertIn("released", data)
        status = check_archive(self.case, self.archive, self.workspace.root, require_manifest=True)
        self.assertEqual(status["manifest"], "passed")
        self.assertEqual(status["compilation"], "not_run")
        with self.assertRaisesRegex(MinerError, "already exists"):
            export_archive(self.case, self.workspace.root, self.archive)
        with self.assertRaisesRegex(MinerError, "outside"):
            export_archive(self.case, self.workspace.root, self.workspace.root / "dump")

    def test_artifacts_inputs_and_missing_manifest(self):
        shutil.copytree(self.archive, self.out)
        for file in ("dependencies.json", "leanchecker-modules.log", "axioms.log", "history.json",
                     "consistency.log", "receipt.json"):
            with self.subTest(file=file):
                path = self.out / file
                original = path.read_bytes()
                path.write_bytes(original + b" ")
                with self.assertRaisesRegex(MinerError, file):
                    check_archive(self.case, self.out)
                path.write_bytes(original)
        case = self.out.parent / "edited"
        shutil.copytree(self.case, case)
        for file in ("foundation.lean", "source.md", "case.json"):
            with self.subTest(file=file):
                path = case / file
                original = path.read_bytes()
                path.write_bytes(original + b"\n")
                with self.assertRaisesRegex(MinerError, file):
                    check_archive(case, self.out)
                path.write_bytes(original)
        (self.out / "manifest.json").rename(self.out.parent / "dropped.json")
        with self.assertRaisesRegex(MinerError, "manifest"):
            check_archive(case, self.out, require_manifest=True)
        self.assertEqual(check_archive(case, self.out)["manifest"], "absent")

    def test_wrong_case_terms_and_receipt(self):
        case = self.out.parent / "edited"
        shutil.copytree(self.case, case)
        save_json(case / "proofs/arithmetic.json", {"square-expansion": "by trivial"})
        with self.assertRaisesRegex(MinerError, "Solution.lean"):
            export_archive(case, self.workspace.root, self.out)
        self.assertFalse(self.out.exists())
        unverified = self.out.parent / "unverified"
        shutil.copytree(self.workspace.root, unverified, ignore=shutil.ignore_patterns("verification-*.json"))
        with self.assertRaisesRegex(MinerError, "receipt"):
            export_archive(self.case, unverified, self.out)
        self.assertFalse(self.out.exists())

    def test_incomplete_leanchecker_and_parallel_verification(self):
        with patch("math_miner.release.lean.run_lake", return_value="replaying Solution"):
            with self.assertRaisesRegex(MinerError, "Incomplete"):
                replay_modules(self.workspace)
        with self.workspace.verification_lock():
            with self.assertRaisesRegex(MinerError, "verification"):
                export_archive(self.case, self.workspace.root, self.out)
        self.assertFalse(self.out.exists())

    def test_replay_log_must_cover_exact_modules_even_with_new_digest(self):
        shutil.copytree(self.archive, self.out)
        log = self.out / "leanchecker-modules.log"
        path = self.out / "manifest.json"
        manifest = load_json(path)
        original = log.read_text().splitlines()
        for lines in (original[1:], original + original[:1], original + ["replaying Other"]):
            log.write_text("\n".join(lines) + "\n")
            manifest["artifacts"][log.name] = checksum(log)
            save_json(path, manifest)
            with self.subTest(lines=lines), self.assertRaisesRegex(MinerError, "replay log"):
                check_archive(self.case, self.out, require_manifest=True)

    def test_replay_imports_checks_output_and_archive_before_and_after(self):
        args = self.case, self.workspace.root, self.archive
        with patch("math_miner.release.lean.run_lake",
                   side_effect=["", "replaying Solution with --fresh"]) as lake:
            report = replay_imports(*args, timeout=240)
            self.assertEqual(report["leanchecker_fresh"], "passed")
            self.assertEqual(report["comparator"], "not_run")
            self.assertEqual(report["solution_sha256"],
                             load_json(self.archive / "receipt.json")["solution_sha256"])
            lake.assert_called_with(self.workspace.project, "env", "leanchecker", "--verbose", "--fresh",
                                    "Solution", timeout=240)
        for output in ("", "replaying Solution", "replaying Foundation with --fresh",
                       "replaying Solution with --fresh\nreplaying Reuse"):
            with self.subTest(output=output), patch("math_miner.release.lean.run_lake", return_value=output):
                with self.assertRaisesRegex(MinerError, "did not confirm"):
                    replay_imports(*args)
        with self.assertRaisesRegex(MinerError, "positive"):
            replay_imports(*args, timeout=0)
        with self.workspace.verification_lock(), self.assertRaisesRegex(MinerError, "verification"):
            replay_imports(*args)

    def test_replay_imports_rejects_edits_and_checker_failure(self):
        shutil.copytree(self.archive, self.out)
        args = self.case, self.workspace.root, self.out
        with patch("math_miner.release.lean.run_lake",
                   side_effect=["", MinerError("checker failed")]):
            with self.assertRaisesRegex(MinerError, "checker failed"):
                replay_imports(*args)

        def edit(_, *argv, **kwargs):
            if "--fresh" in argv:
                with (self.out / "Solution.lean").open("a", encoding="utf-8") as file:
                    file.write("\n")
                return "replaying Solution with --fresh"
            return ""

        with patch("math_miner.release.lean.run_lake", side_effect=edit):
            with self.assertRaisesRegex(MinerError, "changed during"):
                replay_imports(*args)
        with patch("math_miner.release.lean.run_lake") as lake:
            with self.assertRaisesRegex(MinerError, "Solution.lean"):
                replay_imports(*args)
            lake.assert_not_called()

    def test_concurrent_edit_and_replay_failure_leave_no_partial_export(self):
        case = self.out.parent / "edited"
        shutil.copytree(self.case, case)

        def change_case(_):
            with (case / "foundation.lean").open("a") as file:
                file.write("\n")
            return "replaying Solution\n"

        with patch("math_miner.release.inspect_proofs",
                   return_value=(load_json(self.archive / "dependencies.json"), "ok")):
            for failure in (MinerError("checker interrupted"), change_case):
                with patch("math_miner.release.replay_modules", side_effect=failure):
                    with self.assertRaises(MinerError):
                        export_archive(case, self.workspace.root, self.out, leanchecker=True)
                self.assertFalse(self.out.exists())
                self.assertEqual(list(self.out.parent.glob(".math-miner-export-*")), [])

    def test_ledger_requires_one_success_per_block_and_ordered_prerequisites(self):
        entries = public_history(self.workspace)
        successes = [e for e in entries if e["outcome"] == "passed"]
        for damaged in (successes[1:], successes + successes[:1]):
            with self.assertRaises(MinerError):
                timing(self.workspace.plan, damaged)
        successes[0]["finished_at"] = successes[-1]["finished_at"] + 1
        with self.assertRaisesRegex(MinerError, "upstream"):
            timing(self.workspace.plan, successes)
