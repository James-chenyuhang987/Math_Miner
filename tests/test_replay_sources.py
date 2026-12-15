from io import BytesIO
import shutil
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from math_miner.__main__ import replay
from math_miner.plan import MinerError, Plan, load_json, save_json
from math_miner.sources import cache_file, fetch_sources, sha, transform
from math_miner.workspace import Workspace

EXAMPLE = Path(__file__).resolve().parents[1] / "examples" / "odd-sum"


class LockedSourcesTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.case = self.root / "case"
        self.source = self.root / "upstream"
        shutil.copytree(EXAMPLE, self.case)
        self.source.mkdir()
        self.raw = b"-- demo\ntheorem old_name : True := trivial\n-- omit\n"
        self.output = b"theorem new_name : True := trivial\n"
        (self.source / "Locked.lean").write_bytes(self.raw)
        data = load_json(self.case / "case.json")
        data["lean"]["module_lock"] = "sources.lock.json"
        save_json(self.case / "case.json", data)
        self.entry = dict(name="Locked", upstream_sha256=sha(self.raw), sha256=sha(self.output),
                          replace=[["old_name", "new_name"]], keep_lines=[[2, 2]])
        self.lock = dict(version=1, repo="owner/project", revision="f" * 40, prefix="src", modules=[self.entry])
        self.write_lock()

    def write_lock(self):
        save_json(self.case / "sources.lock.json", self.lock)

    def make_tar(self, filename, members):
        target = self.root / filename
        with tarfile.open(target, "w:gz") as archive:
            for name, data in members:
                item = tarfile.TarInfo(name)
                if data is None:
                    item.type = tarfile.SYMTYPE
                    item.linkname = "outside"
                    archive.addfile(item)
                else:
                    item.size = len(data)
                    archive.addfile(item, BytesIO(data))
        return target

    def test_pinned_archives_respect_paths_overrides_and_resume(self):
        other = dict(self.entry, name="Other", sha256=sha(b"other\n"),
                     upstream_sha256=sha(b"other\n"), replace=[], keep_lines=[],
                     origin=dict(repo="alt/snapshot", revision="e" * 40, path="lib/Extra.lean"))
        self.lock["modules"].append(other)
        self.write_lock()
        target = cache_file(self.case, other)
        first = self.make_tar("first.tar.gz", [
            ("../unrelated", b"ignore me"), ("project-" + "f"*40 + "/src/Locked.lean", self.raw)])
        second = self.make_tar("second.tar.gz", [
            ("snapshot-" + "e"*40 + "/lib/Extra.lean", b"other\n")])
        with patch("math_miner.sources.download", side_effect=AssertionError):
            with self.assertRaisesRegex(MinerError, "Missing locked source"):
                fetch_sources(self.case, source_archives=[first])
            self.assertEqual(fetch_sources(self.case, source_archives=[first, second])["fetched"], 2)
            self.assertEqual(cache_file(self.case, self.entry).read_bytes(), self.output)
            self.assertEqual(target.read_bytes(), b"other\n")
            self.assertEqual(Plan(self.case).missing_modules, [])
            target.write_bytes(b"damaged")
            result = fetch_sources(self.case, source_archives=[second])
            self.assertEqual((result["fetched"], result["cached"]), (1, 1))
            self.assertEqual(target.read_bytes(), b"other\n")
        self.assertFalse((self.root / "unrelated").exists())

    def test_tar_rejects_unpinned_paths_duplicate_members_links_and_bad_hashes(self):
        name = "project-" + "f" * 40 + "/src/Locked.lean"
        for files, error in (
            ([(name.replace("f"*40, "main"), self.raw)], "Missing"),
            ([(name, self.raw), (name, self.raw)], "Duplicate"),
            ([(name, None)], "Invalid"),
            ([(name, b"changed")], "SHA-256"),
        ):
            with self.subTest(error=error):
                archive = self.make_tar("invalid.tar.gz", files)
                with self.assertRaisesRegex(MinerError, error):
                    fetch_sources(self.case, source_archives=[archive])
                self.assertFalse(cache_file(self.case, self.entry).exists())
        with self.assertRaisesRegex(MinerError, "either"):
            fetch_sources(self.case, self.source, source_archives=[archive])
        with self.assertRaisesRegex(MinerError, "Cannot read"):
            fetch_sources(self.case, source_archives=[self.source / "Locked.lean"])

    def test_tar_applies_the_source_limit_before_reading_the_payload(self):
        name = "project-" + "f" * 40 + "/src/Locked.lean"
        archive = self.make_tar("test.tar.gz", [(name, self.raw)])
        with patch("math_miner.sources.MAX_SIZE", 10), self.assertRaisesRegex(MinerError, "Invalid"):
            fetch_sources(self.case, source_archives=[archive])
        self.assertFalse(cache_file(self.case, self.entry).exists())

    def test_offline_fetch_is_frozen_and_can_be_repaired(self):
        self.assertEqual(Plan(self.case).missing_modules, ["Locked"])
        with self.assertRaisesRegex(MinerError, "fetch"):
            Workspace.prepare(self.case, self.root / "run")
        with patch("math_miner.sources.download", side_effect=AssertionError):
            self.assertEqual(fetch_sources(self.case, self.source)["fetched"], 1)
            self.assertEqual(fetch_sources(self.case)["cached"], 1)
        path = cache_file(self.case, self.entry)
        self.assertEqual(path.read_bytes(), self.output)
        path.write_bytes(b"broken")
        with self.assertRaisesRegex(MinerError, "SHA-256"):
            Plan(self.case)
        fetch_sources(self.case, self.source)
        run = Workspace.prepare(self.case, self.root / "run")
        path.unlink()
        self.assertFalse(Workspace(run.root).plan.missing_modules)
        self.assertEqual((run.project / "Locked.lean").read_bytes(), self.output)
        self.assertIn("input/sources.lock.json", load_json(run.root / "snapshot.json"))

    def test_wrong_hash_never_publishes_a_module(self):
        with self.assertRaisesRegex(MinerError, "Upstream"):
            transform(self.entry, self.raw + b"x")
        self.entry["sha256"] = "a" * 64
        self.write_lock()
        with self.assertRaisesRegex(MinerError, "Adapted"):
            fetch_sources(self.case, self.source)
        self.assertFalse(cache_file(self.case, self.entry).exists())

    def test_fails_closed_for_ambiguous_edits_invalid_names_and_duplicate_paths(self):
        with self.assertRaisesRegex(MinerError, "one matching"):
            transform(dict(self.entry, replace=[["--", ""]]), self.raw)
        with self.assertRaisesRegex(MinerError, "outside"):
            transform(dict(self.entry, keep_lines=[[2, 99]]), self.raw)
        for changes in (dict(revision="main"), dict(prefix="../code"), dict(repo="other/foo/bar"),
                        dict(modules=[self.entry, dict(self.entry, name="locked")]),
                        dict(modules=[dict(self.entry, name="a../test")]),
                        dict(modules=[dict(self.entry, keep_lines=[[2, 3], [3, 4]])])):
            with self.subTest(changes=changes):
                save_json(self.case / "sources.lock.json", dict(self.lock, **changes))
                with self.assertRaises(MinerError):
                    fetch_sources(self.case, self.source)

    def test_https_fetch_is_pinned_and_a_failed_batch_can_resume(self):
        self.lock["modules"].append(dict(self.entry, name="Other", sha256=sha(b"other\n"),
                                         replace=[], keep_lines=[], upstream_sha256=sha(b"other\n")))
        self.write_lock()

        def read(url):
            self.assertTrue(url.startswith("https://raw.githubusercontent.com/owner/project/" + "f" * 40 + "/src/"))
            return self.raw if url.endswith("/Locked.lean") else b"wrong"

        with patch("math_miner.sources.download", side_effect=read), self.assertRaises(MinerError):
            fetch_sources(self.case)
        with patch("math_miner.sources.download", return_value=b"other\n") as retried:
            self.assertEqual(fetch_sources(self.case)["cached"], 1)
            retried.assert_called_once()


class ReplayTests(unittest.TestCase):
    def test_parallel_replay_validates_ready_work_exactly_once(self):
        with tempfile.TemporaryDirectory() as tmp:
            run = Workspace.prepare(EXAMPLE, Path(tmp) / "run")
            with self.assertRaisesRegex(MinerError, "jobs"):
                replay(run, EXAMPLE / "proofs", False, jobs=0)
            result = replay(run, EXAMPLE / "proofs", False, jobs=2)
            self.assertEqual(result["verification"]["status"], "verified")
            self.assertCountEqual(result["completed_blocks"], run.plan.block_order)
            attempts = {entry["block"]: entry for entry in run.history()}
            self.assertEqual(len(run.history()), 3)
            self.assertLessEqual(max(attempts[b]["finished_at"] for b in ("arithmetic", "recurrence")),
                                 attempts["induction"]["started_at"])

    def test_failure_releases_only_automatic_claims_and_resumes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            run = Workspace.prepare(EXAMPLE, root / "run")
            source = EXAMPLE / "proofs"
            proofs = root / "proofs"
            shutil.copytree(source, proofs)
            bad = proofs / "arithmetic.json"
            save_json(bad, {"square-expansion": "by sorry"})
            with self.assertRaises(MinerError):
                replay(run, proofs, False)
            state = run.status()["blocks"]["arithmetic"]
            self.assertEqual(state["state"], "ready")
            self.assertTrue(state["diagnostics"])
            result = replay(run, proofs, False, keep_going=True, jobs=2)
            self.assertEqual(result["completed_blocks"], ["recurrence"])
            self.assertEqual(list(result["failed_blocks"]), ["arithmetic"])
            self.assertEqual(result["blocked_blocks"]["induction"]["waiting_for"], ["arithmetic"])
            self.assertEqual(result["verification"]["status"], "not_run")
            self.assertEqual(len(run.history("arithmetic")), 2)
            shutil.copyfile(source / bad.name, bad)
            result = replay(run, proofs, False, keep_going=True)
            self.assertEqual(result["completed_blocks"], ["arithmetic", "induction"])
            self.assertEqual(result["verification"]["status"], "verified")
            self.assertEqual(len(run.history("recurrence")), 1)

    def test_claim_is_private_and_bad_json_records_one_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            run = Workspace.prepare(EXAMPLE, root / "run")
            manual = run.claim("replay")
            run.drop_automatic_claim(manual["block"], "bad-token")
            (root / "recurrence.json").write_text("{")
            result = replay(run, root, False, keep_going=True)
            self.assertEqual(result["claimed_blocks"], ["arithmetic"])
            self.assertEqual(manual, run.claim("replay"))
            self.assertEqual(len(run.history("recurrence")), 1)
            self.assertEqual(run.status()["blocks"]["recurrence"]["state"], "ready")
