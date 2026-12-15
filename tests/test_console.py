"""Check the archived theorem desk, paper drafts, read-only run and #732 replay."""

import json
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile

from math_miner.plan import PaperPlan, Plan, load_json
from math_miner.schedule import block_order
from math_miner.workspace import Workspace, checksum
from scripts.console import run_data
from scripts.export_console import CASE, LIBRARY, OUTPUT, ROOT, render, render_library, snapshot


class ConsoleTests(unittest.TestCase):
    def test_library_only_contains_checked_receipt_targets(self):
        self.assertEqual(LIBRARY.read_text(encoding="utf-8"), render_library())
        records = json.loads(LIBRARY.read_text(encoding="utf-8").split(" = ", 1)[1].strip()[:-1])
        receipts = {p.parent.name: load_json(p) for p in (ROOT / "verified").glob("*/receipt.json")}
        self.assertCountEqual([record["id"] for record in records], receipts)
        for record in records:
            receipt = receipts[record["id"]]
            self.assertCountEqual(record["targets"], receipt["targets"])
            self.assertEqual(record["sha"], receipt["solution_sha256"])
            self.assertTrue(all(b["claims"] for b in record["blocks"]))

    def test_local_progress_is_read_only_and_omits_tokens(self):
        with TemporaryDirectory() as tmp:
            work = Workspace.prepare(ROOT / "examples" / "odd-sum", Path(tmp) / "run")
            initial = checksum(work.database_path)
            data = run_data(work.root)
            self.assertEqual(initial, checksum(work.database_path))
            self.assertEqual(data["recommended"], 1)
            self.assertEqual([b["state"] for b in data["blocks"]], ["ready", "ready", "blocked"])
            job = work.claim("test-reader", "arithmetic")
            before = checksum(work.database_path)
            data = run_data(work.root)
            self.assertEqual(data["recommended"], 2)
            self.assertEqual(data["blocks"][0]["state"], "claimed")
            self.assertEqual(data["blocks"][0]["worker"], "test-reader")
            self.assertNotIn(job["token"], json.dumps(data))
            self.assertNotIn(str(work.root), json.dumps(data))
            self.assertEqual(before, checksum(work.database_path))
            work.release(job["block"], job["token"], "done")
            self.assertEqual(run_data(work.root)["recommended"], 1)

    def test_reused_goal_does_not_create_a_fake_worker_slot(self):
        with TemporaryDirectory() as tmp:
            case = Path(tmp) / "reuse"
            shutil.copytree(ROOT / "examples" / "odd-sum", case)
            data = load_json(case / "case.json")
            data["targets"] = ["distributivity"]
            data["nodes"] = [n for n in data["nodes"] if n["id"] == "distributivity"]
            data["nodes"][0]["kind"] = "theorem"
            data["lean"]["declarations"] = [d for d in data["lean"]["declarations"]
                                            if d["coverage"] == "reuse"]
            data["lean"]["blocks"] = []
            (case / "case.json").write_text(json.dumps(data), encoding="utf-8")
            work = Workspace.prepare(case, Path(tmp) / "run")
            result = run_data(work.root)
            self.assertEqual(result["targets"], ["MathMinerDemo.mul_add"])
            self.assertEqual(result["reused"][0]["reuse_from"], "Nat.mul_add")
            self.assertNotIn("term", result["reused"][0])
            self.assertFalse(result["blocks"])
            self.assertIsNone(result["recommended"])

    @unittest.skipUnless(shutil.which("node"), "Node.js is optional for the Python CLI")
    def test_exported_drafts_reopen_in_paper_plan(self):
        with TemporaryDirectory() as tmp:
            subprocess.run(["node", "tests/console_plan.cjs", tmp], cwd=ROOT, check=True, timeout=25)
            for filename in ("user", "empty", "suggested-733", "suggested-745",
                             "erdos-607", "erdos-716", "erdos-728", "erdos-748"):
                folder = Path(tmp) / filename
                with ZipFile(folder.with_suffix(".zip")) as archive:
                    self.assertCountEqual(archive.namelist(), ["case.json", "source.txt"])
                    self.assertIsNone(archive.testzip())
                    archive.extractall(folder)
                paper = PaperPlan(folder)
                self.assertEqual(paper.targets, ["target"])
                self.assertEqual(set(paper.open_gaps), set(paper.nodes))
                self.assertNotIn("lean", paper.case)
                for key, node in paper.nodes.items():
                    self.assertEqual(paper.excerpt(key), node["statement"])
                self.assertEqual(set(paper.relevant_nodes), set(paper.nodes))
                expected = {
                    "user": [[], [1], [2]], "empty": [[]],
                    "suggested-733": [[], [], [1], [2, 3]],
                    "suggested-745": [[], [1], [1], [2, 3]],
                    "erdos-607": [[], [1], [], [2, 3]],
                    "erdos-716": [[], [1], [2], [3]],
                    "erdos-728": [[], [1], [2], [3]],
                    "erdos-748": [[], [], [2], [1, 3]],
                }[filename]
                nodes = [f"step-{n}" for n in range(1, len(expected))] + ["target"]
                self.assertEqual(paper.paper_graph, {
                    key: [f"step-{n}" for n in parents]
                    for key, parents in zip(nodes, expected, strict=True)
                })

    def test_preview_matches_archive(self):
        self.assertEqual(OUTPUT.read_text(encoding="utf-8"), render())
        self.assertEqual(len(snapshot()["tasks"]), 22)

    def test_graph_preserves_reachability_and_scheduler_order(self):
        plan = Plan(ROOT / "examples" / CASE)
        data = snapshot()
        self.assertEqual(
            [t["key"] for t in sorted(data["tasks"], key=lambda t: -t["depth"])],
            list(block_order(plan, "depth")),
        )
        seen = {}
        original = {}
        for t in data["tasks"]:
            parents = set(plan.block_graph[t["key"]])
            original[t["key"]] = parents.union(*(original[p] for p in parents))
            deps = set(t["deps"])
            sources = deps.union(*(seen[d] for d in deps))
            self.assertEqual(
                {plan.block_order[i - 1] for i in sources},
                original[t["key"]],
            )
            self.assertFalse(any(seen[d] & deps for d in deps))
            seen[t["id"]] = sources
        done = set()
        for i in data["history"]:
            self.assertLessEqual(seen[i], done)
            done.add(i)
        self.assertEqual(done, set(seen))

    @unittest.skipUnless(shutil.which("node"), "Node.js is optional for the Python CLI")
    def test_offline_queue(self):
        subprocess.run(
            ["node", "tests/console_replay.cjs"], cwd=ROOT,
            check=True, timeout=25,
        )
