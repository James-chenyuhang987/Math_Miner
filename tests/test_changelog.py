from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts.check_updates import audit_catalog, audit_replays, check, index_entries
from scripts.record_update import (
    CASES_END, CASES_START, checked_archives, evidence, local_links, read_history, record, with_cases,
    with_followups,
)


ROOT = Path(__file__).resolve().parents[1]
NOTES = ROOT / "updates"
SUMMARY = ROOT / "CHANGELOG.md"
INDEX = NOTES / "README.md"


class ChangelogTests(unittest.TestCase):
    def test_case_directory_lists_every_receipt_once(self):
        index = INDEX.read_text(encoding="utf-8")
        notes = read_history(NOTES, index, SUMMARY.read_text(encoding="utf-8"), "9999-12-31")
        self.assertEqual(index, with_cases(NOTES, index, notes))
        self.assertEqual(index.count(CASES_START), 1)
        self.assertEqual(index.count(CASES_END), 1)
        table = index.split(CASES_START)[1].split(CASES_END)[0]
        links = [p for _, p in local_links(NOTES, table) if p.name == "receipt.json"]
        self.assertCountEqual(links, (ROOT / "verified").glob("*/receipt.json"))

    def test_offline_check_covers_published_archives_and_evidence_tables(self):
        result = check(ROOT, archives=True)
        receipts = list((ROOT / "verified").glob("*/receipt.json"))
        self.assertIn(f"离线核对 {len(receipts)} 个归档", result)
        self.assertIn("未运行 Lean", result)
        self.assertIn(f"证明目录的 {len(receipts)} 个案例", result)
        self.assertIn("空环境重放报告", result)

    def test_each_batch_is_indexed_once_in_both_orders(self):
        batches = []
        for note in NOTES.glob("*.md"):
            if note == INDEX:
                continue
            match = re.fullmatch(r"(\d{4}-\d\d-\d\d)-(\d{2,})-[a-z0-9-]+\.md", note.name)
            self.assertIsNotNone(match, note.name)
            day, number = match.groups()
            date.fromisoformat(day)
            batches.append((day, int(number), note.name))
            title = note.read_text(encoding="utf-8").splitlines()[0]
            self.assertRegex(title, rf"^# (?:{day} · )?{number} · \S")
        batches.sort()
        self.assertTrue(batches)
        expected = [(day, f"{i:02d}", name)
                    for i, (day, _, name) in enumerate(batches, 1)]
        self.assertEqual([i for _, i, _ in batches], list(range(1, len(batches) + 1)))
        index = re.findall(r"^- \[([\d-]+) · (\d+) · .+?\]\(([^)]+)\)",
                           INDEX.read_text(encoding="utf-8"), re.MULTILINE)
        self.assertEqual(index, expected)
        summary = []
        day = None
        for line in SUMMARY.read_text(encoding="utf-8").splitlines():
            if line.startswith("## "):
                day = line[3:]
            if line.startswith("- ["):
                match = re.fullmatch(r"- \[(\d+) · .+?\]\(updates/([^)]+)\) \S.*", line)
                self.assertIsNotNone(match, line)
                summary.append((day, *match.groups()))
        self.assertEqual(summary, expected[::-1])

    def test_local_links(self):
        for page in [SUMMARY, *NOTES.glob("*.md")]:
            for raw, path in local_links(page.parent, page.read_text(encoding="utf-8")):
                with self.subTest(page=page.name, link=raw):
                    self.assertTrue(path.is_relative_to(ROOT) and path.exists())

    def test_followups_match_references_in_later_notes(self):
        index = INDEX.read_text(encoding="utf-8")
        notes = read_history(NOTES, index, SUMMARY.read_text(encoding="utf-8"), "9999-12-31")
        self.assertEqual(index, with_followups(NOTES, index, notes))

    def test_every_shipped_case_has_a_link_to_its_receipt_in_a_note(self):
        links = set()
        for page in NOTES.glob("*.md"):
            if page != INDEX:
                links.update(path for _, path in local_links(NOTES, page.read_text(encoding="utf-8")))
        for receipt in (ROOT / "verified").glob("*/receipt.json"):
            self.assertIn(receipt, links)


class RecordTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.notes = self.root / "updates"
        self.notes.mkdir()
        self.index = self.notes / "README.md"
        self.log = self.root / "CHANGELOG.md"
        self.first = "2026-12-14-01-old.md"
        (self.notes / self.first).write_text("# 01 · 开始\n", encoding="utf-8")
        self.index.write_text(f"# 详记\n\n- [2026-12-14 · 01 · 开始]({self.first})\n", encoding="utf-8")
        self.log.write_text("# 摘要\n\n## 2026-12-14\n\n"
                            f"- [01 · 框架](updates/{self.first}) 开始。\n", encoding="utf-8")
        self.args = dict(slug="example", topic="框架", title="新增检查", summary="测试通过。",
                         body="核对了[旧版](" + self.first + ")。",
                         now=datetime.fromisoformat("2026-12-14T15:59:00+00:00"))

    def write(self, **kwargs):
        return record(self.root, **(self.args | kwargs))

    def snapshot(self):
        return {p.name: p.read_bytes() for p in self.root.rglob("*.md")}

    def baseline(self):
        if not shutil.which("git"):
            self.skipTest("Git is absent")
        def run(*args):
            return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

        run("init", "--quiet")
        run("add", "updates", "CHANGELOG.md")
        return run("write-tree")

    def test_check_without_git_and_stale_backlinks(self):
        self.write()
        self.assertIn("2 批详记", check(self.root, now=self.args["now"]))
        text = self.index.read_text(encoding="utf-8").replace("[02](", "[03](")
        self.index.write_text(text, encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "后续引用"):
            check(self.root, now=self.args["now"])

    def test_git_comparison_includes_new_files_and_staged_changes(self):
        base = self.baseline()
        self.assertIn("新增 0 批", check(self.root, base, now=self.args["now"]))
        code = self.root / "new file.lean"
        code.write_text("example : True := trivial\n", encoding="utf-8")
        for staged in (False, True):
            if staged:
                subprocess.run(["git", "add", code.name], cwd=self.root, check=True)
            with self.subTest(staged=staged), self.assertRaisesRegex(ValueError, "没有新增详记"):
                check(self.root, base, now=self.args["now"])
        self.write()
        old = self.snapshot()
        self.assertIn("新增 1 批", check(self.root, base, now=self.args["now"]))
        self.assertEqual(self.snapshot(), old)
        with self.assertRaisesRegex(ValueError, "Git 核对失败"):
            check(self.root, "unknown-revision", now=self.args["now"])

    def test_git_comparison_detects_rewriting_prior_notes(self):
        base = self.baseline()
        self.write()
        path = self.notes / self.first
        path.write_text(path.read_text(encoding="utf-8") + "擅自修改\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "原有详记发生变更"):
            check(self.root, base, now=self.args["now"])

    def test_staged_code_needs_a_staged_entry_even_when_the_worktree_is_complete(self):
        base = self.baseline()
        code = self.root / "验证 文件.lean"
        code.write_text("example : True := trivial\n", encoding="utf-8")
        self.write(body="检查[证明](../验证%20文件.lean)通过。")
        subprocess.run(["git", "add", "--", code.name], cwd=self.root, check=True)
        self.assertIn("新增 1 批", check(self.root, base, since_last=True, now=self.args["now"]))
        with self.assertRaisesRegex(ValueError, "暂存区.*没有新增详记"):
            check(self.root, base, staged=True, now=self.args["now"])
        subprocess.run(["git", "add", "updates", "CHANGELOG.md"], cwd=self.root, check=True)
        index = self.root / ".git/index"
        before = index.read_bytes()
        code.write_text("工作目录里尚未记录的后续修改\n", encoding="utf-8")
        (self.notes / self.first).write_text("# 修改了工作目录中的旧记录\n", encoding="utf-8")
        old = self.snapshot()
        result = check(self.root, base, since_last=True, staged=True, now=self.args["now"])
        self.assertIn("仅检查 Git 暂存区", result)
        self.assertIn("新增 1 批", result)
        self.assertEqual(before, index.read_bytes())
        self.assertEqual(old, self.snapshot())

    def test_staged_journal_must_match_staged_bytes_and_both_indexes(self):
        base = self.baseline()
        file = self.root / "draft.md"
        file.write_text("version one\n")
        subprocess.run(["git", "add", file.name], cwd=self.root, check=True)
        file.write_text("version two\n")
        self.write(body="审阅[草稿](../draft.md)。")
        subprocess.run(["git", "add", "updates"], cwd=self.root, check=True)
        with self.assertRaisesRegex(ValueError, "暂存区.*索引"):
            check(self.root, base, staged=True, now=self.args["now"])
        subprocess.run(["git", "add", "CHANGELOG.md"], cwd=self.root, check=True)
        with self.assertRaisesRegex(ValueError, "暂存区.*root"):
            check(self.root, base, staged=True, since_last=True, now=self.args["now"])
        subprocess.run(["git", "add", file.name], cwd=self.root, check=True)
        check(self.root, base, staged=True, since_last=True, now=self.args["now"])

    def test_staged_archive_reads_only_index_objects(self):
        base = self.baseline()
        for folder in ("examples", "verified"):
            shutil.copytree(ROOT / folder / "erdos-732", self.root / folder / "erdos-732")
        self.write(cases=["erdos-732"])
        subprocess.run(["git", "add", "examples", "verified", "updates", "CHANGELOG.md"],
                       cwd=self.root, check=True)
        receipt = self.root / "verified/erdos-732/receipt.json"
        receipt.write_text("broken\n")
        result = check(self.root, base, staged=True, archives=True, since_last=True, now=self.args["now"])
        self.assertIn("19 条直接引用", result)
        subprocess.run(["git", "add", "verified"], cwd=self.root, check=True)
        shutil.copyfile(ROOT / "verified/erdos-732/receipt.json", receipt)
        with self.assertRaisesRegex(ValueError, "暂存区.*归档核对失败"):
            check(self.root, base, staged=True, archives=True, now=self.args["now"])

    def test_staged_reader_never_follows_external_links(self):
        base = self.baseline()
        with TemporaryDirectory() as outside:
            (self.root / "linked").symlink_to(outside, target_is_directory=True)
            subprocess.run(["git", "add", "linked"], cwd=self.root, check=True)
            with self.assertRaisesRegex(ValueError, "普通文件"):
                check(self.root, base, staged=True, now=self.args["now"])

    def test_staged_defaults_to_head_and_ignores_intent_to_add(self):
        self.baseline()
        def run(*args):
            return subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True)
        # Point the temporary repository at its first commit without invoking commit hooks.
        tree = run("write-tree").stdout.strip()
        commit = run("-c", "user.email=test@example.org", "-c", "user.name=Tester",
                     "commit-tree", tree, "-m", "Initial records").stdout.strip()
        run("update-ref", "HEAD", commit)
        code = self.root / "new.lean"
        code.write_text("example : True := trivial\n")
        run("add", "-N", code.name)
        result = check(self.root, staged=True, now=self.args["now"])
        self.assertIn("对比 HEAD，有 0 个项目文件变动", result)
        code.write_text("")
        run("add", code.name)
        with self.assertRaisesRegex(ValueError, "没有新增详记"):
            check(self.root, staged=True, now=self.args["now"])

    def test_staged_detects_concurrent_changes_in_the_index(self):
        base = self.baseline()
        entries = index_entries(self.root)
        with patch("scripts.check_updates.index_entries", side_effect=[entries, []]):
            with self.assertRaisesRegex(ValueError, "检查期间暂存区发生变化"):
                check(self.root, base, staged=True, now=self.args["now"])

    def test_journal_requires_real_receipt_links(self):
        path = self.root / "verified" / "new" / "receipt.json"
        path.parent.mkdir(parents=True)
        path.write_text("{}\n", encoding="utf-8")
        self.write(body="`[示意链接](../verified/new/receipt.json)`")
        with self.assertRaisesRegex(ValueError, "未引用验收回执"):
            check(self.root, now=self.args["now"])
        self.write(body="[回执](../verified/new/receipt.json)")
        self.assertIn("1 份回执链接", check(self.root, now=self.args["now"]))

    def test_git_comparison_detects_ignored_new_note(self):
        base = self.baseline()
        (self.root / ".gitignore").write_text("updates/*-example.md\n", encoding="utf-8")
        self.write()
        with self.assertRaisesRegex(ValueError, "忽略规则"):
            check(self.root, base, now=self.args["now"])

    def test_dry_run_midnight_and_index_order(self):
        old = self.snapshot()
        preview = self.write(dry_run=True)
        self.assertEqual(self.snapshot(), old)
        self.assertEqual(self.write(), preview)
        self.assertEqual(preview[0].name, "2026-12-14-02-example.md")
        note, detail, entry = self.write(now=datetime.fromisoformat("2026-12-14T16:00:00+00:00"))
        self.assertEqual(note.name, "2026-12-15-03-example.md")
        self.assertEqual(note.read_text(encoding="utf-8"), detail)
        self.assertEqual(self.snapshot()[self.first], old[self.first])
        log = self.log.read_text(encoding="utf-8")
        self.assertIn("## 2026-12-15\n\n" + entry + "\n## 2026-12-14\n\n" + preview[2], log)
        self.assertTrue(self.index.read_text(encoding="utf-8").endswith(f"]({note.name})\n"))

    def test_bad_input_or_stale_history_does_not_write(self):
        old = self.snapshot()
        for invalid in (dict(slug="../other"), dict(body=" "), dict(title="a\nb"),
                        dict(summary="a\nb"), dict(body="[失效](oops.md)"),
                        dict(body="[越界](../../)"), dict(topic="a]("),
                        dict(now=datetime.fromisoformat("2026-12-12T00:00:00+00:00"))):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                self.write(**invalid)
        self.assertEqual(self.snapshot(), old)
        self.index.write_text("# 空索引\n", encoding="utf-8")
        old = self.snapshot()
        with self.assertRaises(ValueError):
            self.write()
        self.assertEqual(self.snapshot(), old)

    def test_rollback_on_second_index_failure(self):
        old = self.snapshot()
        replace = Path.replace

        def interrupted(source, dest):
            if dest == self.log:
                raise OSError("interrupted")
            return replace(source, dest)

        with patch.object(Path, "replace", interrupted), self.assertRaises(OSError):
            self.write()
        self.assertEqual(self.snapshot(), old)

    def test_concurrent_writers_keep_both_updates(self):
        with ThreadPoolExecutor(max_workers=2) as pool:
            files = list(pool.map(lambda slug: self.write(slug=slug)[0], ("first", "second")))
        self.assertEqual({p.name[11:13] for p in files}, {"02", "03"})
        index = self.index.read_text(encoding="utf-8")
        self.assertEqual(index.count("后续引用"), 1)
        for path in files:
            self.assertTrue(path.exists())
            self.assertEqual(self.log.read_text(encoding="utf-8").count(path.name), 1)
            self.assertEqual(index.count("新增检查](" + path.name + ")"), 1)
            self.assertEqual(index.count(f"[{path.name[11:13]}]({path.name})"), 1)

    def test_followups_ignore_code_and_deduplicate_citations(self):
        first = self.snapshot()[self.first]
        second = self.write(body=f"见[前一批](./{self.first})和[其校验](../updates/{self.first}#检查)。")[0]
        third = self.write(body=f"参考[旧记录]({self.first})，见[另一批]({second.name})。")[0]
        index = self.index.read_text(encoding="utf-8")
        self.assertIn(f"]({self.first})　后续引用 [02]({second.name})、[03]({third.name})\n", index)
        self.assertIn(f"]({second.name})　后续引用 [03]({third.name})\n", index)
        fourth = self.write(body=f"\n`[示例]({self.first})`\n\n~~~md\n[文字]({third.name})\n~~~\n"
                                 "公式 $E[X](b+E V_k)$ 和 `[示例](no-such-file.md)`。")[0]
        self.assertEqual(self.index.read_text(encoding="utf-8").count(fourth.name), 1)
        self.assertEqual((self.notes / self.first).read_bytes(), first)

    def test_case_table_prioritizes_receipts_and_ignores_examples(self):
        self.index.write_text(f"手写说明\n\n{CASES_START}\n{CASES_END}\n\n" +
                              self.index.read_text(encoding="utf-8"), encoding="utf-8")
        demo = self.root / "examples" / "demo"
        demo.mkdir(parents=True)
        (demo / "case.json").write_text('{"title":"计数问题"}', encoding="utf-8")
        receipt = self.root / "verified" / "demo" / "receipt.json"
        receipt.parent.mkdir(parents=True)
        receipt.write_text("{}", encoding="utf-8")
        ref = "[回执](../verified/demo/receipt.json)"
        note = "[说明](../examples/demo/case.json#intro)"
        two = self.write(body=ref + note + ref)[0]
        three = self.write(body=note + note + f"\n\n`{ref}`\n\n~~~\n{ref}\n~~~")[0]
        old = self.snapshot()
        self.write(body=ref, dry_run=True)
        self.assertEqual(self.snapshot(), old)
        four = self.write(body=note + ref)[0]
        index = self.index.read_text(encoding="utf-8")
        self.assertTrue(index.startswith("手写说明\n\n"))
        self.assertIn("| [计数问题](../examples/demo/case.json) | [demo](../verified/demo/receipt.json) | "
                      f"[04]({four.name})、[02]({two.name}) | [03]({three.name}) |", index)
        check(self.root, since_last=True, now=self.args["now"])
        self.index.write_text(index.replace("[04](", "[05]("), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "按案例查阅"):
            check(self.root, now=self.args["now"])

    def test_case_table_cannot_overwrite_surrounding_text(self):
        for markers in (CASES_START, CASES_END, CASES_END + CASES_START,
                        CASES_START + CASES_START + CASES_END,
                        CASES_START + "\n## 手写内容\n" + CASES_END):
            old = self.index.read_text(encoding="utf-8")
            self.index.write_text(markers + "\n" + old, encoding="utf-8")
            before = self.snapshot()
            with self.subTest(markers=markers), self.assertRaisesRegex(ValueError, "起止"):
                self.write()
            self.assertEqual(self.snapshot(), before)
            self.index.write_text(old, encoding="utf-8")

    def test_catalog_rejects_swapped_links_stale_counts_duplicates_and_omissions(self):
        key = "cube-hitting"
        for folder in ("examples", "verified"):
            shutil.copytree(ROOT / folder / key, self.root / folder / key)
        catalog = self.root / "verified/README.md"
        row = next(line for line in (ROOT / "verified/README.md").read_text(encoding="utf-8").splitlines()
                   if f"({key}/receipt.json)" in line)
        results = checked_archives(self.root, [key])
        catalog.write_text(row + "\n\n```\n" + row + "\n```\n", encoding="utf-8")
        self.assertIn("1 个案例", audit_catalog(self.root, results))
        for text in (row.replace(f"({key}/Solution.lean)", "(other/Solution.lean)"),
                     row.replace(f"({key}/receipt.json)", "(other/receipt.json)"),
                     row.replace(f"../examples/{key}/", "../examples/other/"),
                     row.rsplit("|", 2)[0] + "| 900 |", row + "\n" + row, ""):
            catalog.write_text(text, encoding="utf-8")
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "verified/README"):
                audit_catalog(self.root, results)

    def test_fresh_reports_are_paired_with_both_files_and_the_guide(self):
        key = "erdos-733-dense"
        docs = self.root / "docs"
        docs.mkdir()
        guide = docs / "replay-imports.md"
        reports = docs / "replay-imports-results.json"
        row = next(line for line in (ROOT / "docs" / guide.name).read_text(encoding="utf-8").splitlines()
                   if line.startswith("| [") and f"/{key}/receipt.json)" in line)
        guide.write_text(row, encoding="utf-8")
        report = json.loads((ROOT / "docs" / reports.name).read_text(encoding="utf-8"))[key]
        shutil.copytree(ROOT / "verified" / key, self.root / "verified" / key)
        results = checked_archives(ROOT, [key])
        reports.write_text(json.dumps({key: report}), encoding="utf-8")
        self.assertIn("1 份空环境重放报告", audit_replays(self.root, results))
        for field, value in (("receipt_sha256", "0" * 64), ("solution_sha256", "0" * 64),
                             ("olean_sha256", "not-a-digest"), ("targets", True),
                             ("toolchain", "different"), ("comparator", "passed"),
                             ("leanchecker_fresh", "unknown"), ("manifest", "missing")):
            reports.write_text(json.dumps({key: report | {field: value}}), encoding="utf-8")
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, key):
                audit_replays(self.root, results)
        reports.write_text(json.dumps({key: report}), encoding="utf-8")
        for text in ("", row + "\n" + row, row.replace("22 个任务", "21 个任务"),
                     row.replace("15 个目标", "16 个目标"),
                     row.replace("/receipt.json", "/Solution.lean")):
            guide.write_text(text, encoding="utf-8")
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "空环境"):
                audit_replays(self.root, results)

    def test_markdown_in_case_title_does_not_add_links_to_the_table(self):
        self.index.write_text(f"{CASES_START}\n{CASES_END}\n\n" +
                              self.index.read_text(encoding="utf-8"), encoding="utf-8")
        for directory in ("verified", "examples"):
            (self.root / directory / "demo").mkdir(parents=True)
        (self.root / "verified/demo/receipt.json").write_text("{}", encoding="utf-8")
        (self.root / "examples/demo/case.json").write_text(
            '{"title":"标题](bad.md) | [其他"}', encoding="utf-8")
        self.write(body="[回执](../verified/demo/receipt.json)")
        index = self.index.read_text(encoding="utf-8")
        self.assertIn("[demo](../examples/demo/case.json)", index)
        self.assertNotIn("bad.md", index)
        check(self.root, now=self.args["now"])

    def test_disagreeing_display_numbers_dates_and_headings_stop_writes(self):
        for path, before, after in (
            (self.index, " · 01 · ", " · 02 · "),
            (self.log, "## 2026-12-14", "## 2026-12-13"),
            (self.log, "[01 · ", "[09 · "),
            (self.notes / self.first, "# 01 · ", "# 02 · "),
        ):
            original = path.read_text(encoding="utf-8")
            path.write_text(original.replace(before, after), encoding="utf-8")
            old = self.snapshot()
            with self.subTest(path=path.name, before=before), self.assertRaises(ValueError):
                self.write()
            self.assertEqual(self.snapshot(), old)
            path.write_text(original, encoding="utf-8")

    def test_paths_with_spaces_and_fragments_are_checked(self):
        page = self.root / "proof notes.md"
        page.write_text("# Notes\n", encoding="utf-8")
        body = '[公式](../proof%20notes.md#eq) 和 [证明](<../proof notes.md> "Notes")'
        self.assertEqual([p for _, p in local_links(self.notes, body)], [page, page])
        self.write(body=body)
        with self.assertRaisesRegex(ValueError, "无效的项目链接"):
            self.write(body="[无效](<../missing file.md>)")

    def test_numbers_above_99_keep_numeric_order(self):
        index = self.index.read_text(encoding="utf-8")
        summary = self.log.read_text(encoding="utf-8")
        for i in range(2, 100):
            name = f"2026-12-14-{i:02d}-prior.md"
            (self.notes / name).write_text(f"# {i:02d} · 记录\n", encoding="utf-8")
            index += f"- [2026-12-14 · {i:02d} · 记录]({name})\n"
            summary = summary.replace("\n- [", f"\n- [{i:02d} · 文档](updates/{name}) 完成。\n- [", 1)
        self.index.write_text(index, encoding="utf-8")
        self.log.write_text(summary, encoding="utf-8")
        hundred = self.write()[0]
        self.assertEqual(hundred.name, "2026-12-14-100-example.md")
        self.assertEqual(self.write()[0].name, "2026-12-14-101-example.md")
        self.assertIn(f"后续引用 [100]({hundred.name})、[101]", self.index.read_text(encoding="utf-8"))

    def test_receipt_table_checks_legacy_and_sealed_inputs(self):
        for folder in ("examples", "verified"):
            shutil.copytree(ROOT / folder / "erdos-732", self.root / folder / "erdos-732")
        note, detail, _ = self.write(cases=["erdos-732", "erdos-732"])
        self.assertEqual(detail.count("](../verified/erdos-732/receipt.json)"), 1)
        self.assertIn("[4](../verified/erdos-732/receipt.json)", note.read_text(encoding="utf-8"))
        self.assertIn("未提供", detail)
        self.assertIn("1 个案例，4 项验收目标", detail)
        sealed = evidence(ROOT, ["erdos-733-profile"])
        self.assertIn("[16](../verified/erdos-733-profile/receipt.json)", sealed)
        self.assertIn("[已核对](../verified/erdos-733-profile/manifest.json)", sealed)
        old = self.snapshot()
        with self.assertRaises(ValueError):
            self.write(cases=["../outside"])
        (self.root / "verified/erdos-732/Solution.lean").write_text("changed", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "归档核对失败"):
            self.write(cases=["erdos-732"])
        self.assertEqual(self.snapshot(), old)

    def test_archive_audit_rejects_corrupt_artifacts_even_without_a_table(self):
        for folder in ("examples", "verified"):
            shutil.copytree(ROOT / folder / "partition-growth", self.root / folder / "partition-growth")
        self.write(body="[回执](../verified/partition-growth/receipt.json)")
        def audit():
            return check(self.root, archives=True, now=self.args["now"])
        self.assertIn("1 个归档、10 项验收目标和 0 张回执表", audit())
        self.assertIn("1 个归档有文件清单", audit())
        for name in ("Solution.lean", "receipt.json", "dependencies.json", "manifest.json"):
            artifact = self.root / "verified/partition-growth" / name
            original = artifact.read_bytes()
            artifact.write_bytes(b"invalid")
            self.assertIn("1 份回执链接", check(self.root, now=self.args["now"]))
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "归档核对失败 partition-growth"):
                audit()
            artifact.write_bytes(original)
        orphan = self.root / "verified" / "unrecorded"
        orphan.mkdir()
        (orphan / "Solution.lean").write_text("import Lean\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "缺少验收回执 unrecorded"):
            audit()

    def test_archive_tables_use_checked_values_and_ignore_fenced_examples(self):
        for folder in ("examples", "verified"):
            for name in ("erdos-732", "partition-growth"):
                shutil.copytree(ROOT / folder / name, self.root / folder / name)
        demo = evidence(self.root, ["erdos-732"]).replace("[4]", "[99]")
        note, detail, _ = self.write(body=f"~~~md\n{demo}\n~~~", cases=["erdos-732", "partition-growth"])
        self.write(cases=["partition-growth"])
        old = self.snapshot()
        result = check(self.root, archives=True, since_last=True, now=self.args["now"])
        self.assertIn("2 个归档、14 项验收目标和 2 张回执表", result)
        self.assertEqual(old, self.snapshot())
        for before, after in (("| 9 |", "| 8 |"), ("[4](", "[42]("), ("14 项", "20 项"),
                              ("未提供", "已核对"), ("| [partition-growth]", "| [other]"),
                              ("下表由日志工具", "表格由工具"), ("验收目标与回执", "目标")):
            altered = detail.replace(before, after)
            self.assertNotEqual(altered, detail)
            note.write_text(altered, encoding="utf-8")
            with self.subTest(before=before), self.assertRaisesRegex(ValueError, note.name + ".*回执表"):
                check(self.root, archives=True, now=self.args["now"])

    def test_archive_audit_requires_the_published_dependency_graph(self):
        for folder in ("examples", "verified"):
            shutil.copytree(ROOT / folder / "erdos-732", self.root / folder / "erdos-732")
        self.write(cases=["erdos-732"])
        self.assertIn("19 条直接引用", check(self.root, archives=True, now=self.args["now"]))
        path = self.root / "verified/erdos-732/dependencies.json"
        path.rename(path.with_suffix(".missing"))
        with self.assertRaisesRegex(ValueError, "缺少依赖记录"):
            check(self.root, archives=True, now=self.args["now"])
        baseline = self.snapshot()
        with self.assertRaisesRegex(ValueError, "缺少依赖记录"):
            self.write(cases=["erdos-732"])
        self.assertEqual(baseline, self.snapshot())

    def test_since_last_catches_a_second_change_before_git_commit(self):
        base = self.baseline()
        path = self.root / "Proof.lean"
        path.write_text("example : True := trivial\n", encoding="utf-8")
        self.write()
        self.assertIn("相符", check(self.root, base, since_last=True, now=self.args["now"]))
        path.write_text("example : 1 = 1 := rfl\n", encoding="utf-8")
        self.assertIn("新增 1 批", check(self.root, base, now=self.args["now"]))
        with self.assertRaisesRegex(ValueError, "最近一批.*root"):
            check(self.root, base, since_last=True, now=self.args["now"])
        self.write()
        self.assertIn("新增 2 批", check(self.root, base, since_last=True, now=self.args["now"]))

    def test_snapshot_is_portable_and_ignores_build_output(self):
        with self.assertRaisesRegex(ValueError, "没有可用的文件摘要"):
            check(self.root, since_last=True, now=self.args["now"])
        proof = self.root / "examples" / "demo" / "proofs" / "one.json"
        proof.parent.mkdir(parents=True)
        proof.write_text('{"key":"term"}\n', encoding="utf-8")
        _, detail, _ = self.write()
        self.assertNotIn(str(self.root), detail)
        for cache in (self.root / ".math-miner", proof.parent / ".math-miner",
                      proof.parent / "__pycache__", proof.parent / ".lake"):
            cache.mkdir()
            (cache / "temp.lean").write_bytes(b"cache")
        self.assertIn("相符", check(self.root, since_last=True, now=self.args["now"]))
        with TemporaryDirectory() as fresh:
            clone = Path(fresh) / "copy"
            shutil.copytree(self.root, clone, ignore=shutil.ignore_patterns(".math-miner", ".lake", "__pycache__"))
            self.assertIn("相符", check(clone, since_last=True, now=self.args["now"]))
        proof.rename(proof.with_name("two.json"))
        with self.assertRaisesRegex(ValueError, "examples"):
            check(self.root, since_last=True, now=self.args["now"])

    def test_snapshot_checks_both_indexes_and_uncommitted_details(self):
        new, _, _ = self.write()
        for path, before, after, message in (
            (self.index, "# 详记", "# 目录", "indexes"),
            (self.log, "测试通过。", "全部通过。", "indexes"),
            (self.notes / self.first, "开始\n", "开始\n补充\n", "updates"),
            (new, "核对了", "已修改", "updates"),
            (new, "math-miner-snapshot-v1", "ignored-footer", "没有可用"),
        ):
            original = path.read_text(encoding="utf-8")
            self.assertIn(before, original)
            path.write_text(original.replace(before, after), encoding="utf-8")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, message):
                check(self.root, since_last=True, now=self.args["now"])
            path.write_text(original, encoding="utf-8")

    def test_snapshot_hashes_symlinks_without_reading_external_files(self):
        with TemporaryDirectory() as outside:
            docs = self.root / "docs"
            docs.mkdir()
            target = Path(outside) / "private.md"
            target.write_text("one", encoding="utf-8")
            link = docs / "link"
            link.symlink_to(target)
            self.write()
            target.write_text("two", encoding="utf-8")
            self.assertIn("相符", check(self.root, since_last=True, now=self.args["now"]))
            link.unlink()
            link.symlink_to(target.parent, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "docs"):
                check(self.root, since_last=True, now=self.args["now"])

    def test_new_update_cannot_hide_an_edited_uncommitted_note(self):
        note, _, _ = self.write()
        note.write_text(note.read_text(encoding="utf-8").replace("核对了", "替换了"), encoding="utf-8")
        old = self.snapshot()
        with self.assertRaisesRegex(ValueError, "旧记录"):
            self.write()
        self.assertEqual(old, self.snapshot())

    def test_new_update_cannot_promote_a_changed_summary_or_title(self):
        self.write(summary="单文件编译通过。")
        for path, original, updated in (
            (self.index, "新增检查", "新增结论"),
            (self.log, "单文件编译通过。", "整案验收通过。"),
            (self.log, "开始。", "已经完成。"),
        ):
            content = path.read_text(encoding="utf-8")
            self.assertIn(original, content)
            path.write_text(content.replace(original, updated), encoding="utf-8")
            before = self.snapshot()
            for dry_run in (True, False):
                with self.subTest(path=path, dry_run=dry_run), self.assertRaisesRegex(
                        ValueError, "历史标题或摘要"):
                    self.write(dry_run=dry_run)
                self.assertEqual(before, self.snapshot())
            path.write_text(content, encoding="utf-8")
        # Descriptive instructions above a list are editable between batches.
        for path in (self.index, self.log):
            path.write_text("使用说明\n\n" + path.read_text(encoding="utf-8"), encoding="utf-8")
        self.write()
        check(self.root, since_last=True, now=self.args["now"])

    def test_manual_note_does_not_bypass_earlier_history_check(self):
        self.write()
        third = "2026-12-14-03-manual.md"
        (self.notes / third).write_text("# 03 · 手记\n", encoding="utf-8")
        idx = self.index.read_text(encoding="utf-8")
        self.index.write_text(idx + f"- [2026-12-14 · 03 · 手记]({third})\n", encoding="utf-8")
        log = self.log.read_text(encoding="utf-8")
        self.log.write_text(log.replace("- [02", f"- [03 · 手记](updates/{third}) 记录。\n- [02"),
                            encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "没有可用"):
            check(self.root, since_last=True, now=self.args["now"])
        detail = self.notes / self.first
        content = detail.read_text(encoding="utf-8")
        detail.write_text(content + "追加到旧批次的文字\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "旧记录"):
            self.write()
        detail.write_text(content, encoding="utf-8")
        self.write()
        check(self.root, since_last=True, now=self.args["now"])
