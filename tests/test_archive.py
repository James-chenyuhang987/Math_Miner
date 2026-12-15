import re
import shutil
import tempfile
import unittest
from pathlib import Path

from math_miner.archive import check_archive
from math_miner.plan import MinerError, load_json, save_json

ROOT = Path(__file__).resolve().parents[1]


class ArchiveTests(unittest.TestCase):
    def test_all_shipped_archives_reproduce_their_lean_terms(self):
        for archive in (ROOT / "verified").iterdir():
            if not archive.is_dir() or archive.name.startswith("."):
                continue
            with self.subTest(case=archive.name):
                result = check_archive(ROOT / "examples" / archive.name, archive)
                self.assertEqual(result["consistency"], "passed")
                self.assertEqual(result["compilation"], "not_run")

    def test_index_matches_each_archive_and_target_count(self):
        folder = ROOT / "verified"
        expected = {
            receipt.parent.name: len(load_json(receipt)["targets"])
            for receipt in folder.glob("*/receipt.json")
        }
        self.assertTrue(expected)
        rows = re.findall(
            r"^\| \[.+?\]\(\.\./examples/([^/]+)/README\.md\) \| "
            r"\[Solution\.lean\]\(\1/Solution\.lean\) \| "
            r"\[receipt\.json\]\(\1/receipt\.json\) \| (\d+) \|$",
            (folder / "README.md").read_text(encoding="utf-8"), re.MULTILINE,
        )
        self.assertCountEqual([(case, int(count)) for case, count in rows], expected.items())
        for name in expected:
            self.assertTrue((ROOT / "examples" / name / "README.md").is_file(), name)

    def test_offline_receipt_and_tampering(self):
        with tempfile.TemporaryDirectory() as tmp:
            case = Path(tmp) / "case"
            archive = Path(tmp) / "archive"
            shutil.copytree(ROOT / "examples/erdos-745", case, ignore=shutil.ignore_patterns(".math-miner"))
            shutil.copytree(ROOT / "verified/erdos-745", archive)
            self.assertEqual(check_archive(case, archive)["missing_locked_sources"], 48)
            path = archive / "receipt.json"
            original = load_json(path)
            for key in ("targets", "target_contracts", "module_lock_sha256", "challenge_sha256", "checks"):
                with self.subTest(key=key):
                    save_json(path, {k: v for k, v in original.items() if k != key})
                    with self.assertRaisesRegex(MinerError, "receipt"):
                        check_archive(case, archive)
            save_json(path, original)
            graph = case / "paper/PROOF_GRAPH.md"
            contents = graph.read_bytes()
            graph.write_bytes(b"different")
            with self.assertRaisesRegex(MinerError, "PROOF_GRAPH"):
                check_archive(case, archive)
            graph.write_bytes(contents)
            term = case / "proofs/critical.json"
            save_json(term, {"erdos-745": "by trivial"})
            with self.assertRaisesRegex(MinerError, "Solution.lean"):
                check_archive(case, archive)

    def test_pre_manifest_trace_counts_and_edges_are_checked(self):
        case = ROOT / "examples/erdos-732"
        with tempfile.TemporaryDirectory() as tmp:
            archive = Path(tmp) / "archive"
            shutil.copytree(ROOT / "verified/erdos-732", archive)
            path = archive / "dependencies.json"
            saved = load_json(path)
            result = check_archive(case, archive)
            self.assertEqual(result["manifest"], "absent")
            self.assertEqual(result["dependency_edges"], 19)
            graph = saved["dependencies"]
            for field, changed in (
                ("solution_sha256", "0" * 64), ("targets", saved["targets"][::-1]),
                ("edges", 0), ("declarations", 20.0), ("reachable", 0), ("status", "review"),
                ("unplanned", {"unrecorded": []}), ("unconfirmed_reuse", {"bertrand": "unknown"}),
                ("type_dependencies", {"two-sided": ["completion"]}),
                ("type_dependencies", {"no-such-key": []}),
                ("dependencies", dict(list(graph.items())[1:])),
                ("dependencies", graph | {"two-sided": ["no-such-key"]}),
                ("dependencies", graph | {"two-sided": ["upper-bound", "upper-bound"]}),
                ("dependencies", graph | {"two-sided": [{"x": 1}]}),
            ):
                with self.subTest(field=field, changed=changed):
                    save_json(path, saved | {field: changed})
                    with self.assertRaisesRegex(MinerError, "dependencies.json"):
                        check_archive(case, archive)

    def test_trace_rejects_unplanned_edges_cycles_and_unreachable_nodes(self):
        case = ROOT / "examples/erdos-732"
        with tempfile.TemporaryDirectory() as tmp:
            archive = Path(tmp) / "archive"
            shutil.copytree(ROOT / "verified/erdos-732", archive)
            path = archive / "dependencies.json"
            saved = load_json(path)
            for node, deps, message in (
                ("two-sided", ["two-sided"], "Cycle"),
                ("bertrand", ["completion"], "Unplanned"),
                ("exact-bound", [], "unreachable"),
            ):
                with self.subTest(node=node, deps=deps):
                    graph = saved["dependencies"] | {node: deps}
                    save_json(path, saved | {"dependencies": graph, "edges": sum(map(len, graph.values()))})
                    with self.assertRaisesRegex(MinerError, message):
                        check_archive(case, archive)
