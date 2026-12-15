"""Append one Math Miner update and update both Markdown indexes."""

import argparse
from datetime import date, datetime
import fcntl
import json
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
from urllib.parse import unquote, urlsplit
from zoneinfo import ZoneInfo

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from scripts.update_snapshot import INDEX_ROW, footer, recorded_history


ROOT = Path(__file__).resolve().parents[1]
SINGAPORE = ZoneInfo("Asia/Singapore")
NOTE = re.compile(r"(\d{4}-\d\d-\d\d)-(\d{2,})-[a-z0-9-]+\.md")
EVIDENCE_INTRO = "下表由日志工具离线核对归档后生成。此步骤不运行 Lean。"
EVIDENCE_HEADER = "| 案例 | 任务数 | 验收目标与回执 | 证明 | 文件清单 |"
CASES_START = "<!-- math-miner-cases:start -->"
CASES_END = "<!-- math-miner-cases:end -->"


def checked_archives(root, cases):
    """Read each named archive once and retain its offline verification results."""
    from math_miner.archive import check_archive
    from math_miner.plan import MinerError

    results = {}
    for name in dict.fromkeys(cases):
        if not re.fullmatch(r"[a-z][a-z0-9_-]*", name):
            raise ValueError(f"无效的案例名 {name}")
        case = root / "examples" / name
        archive = root / "verified" / name
        if not case.resolve().is_relative_to(root) or not archive.resolve().is_relative_to(root):
            raise ValueError(f"案例或归档目录越出项目路径 {name}")
        try:
            results[name] = check_archive(case, archive)
        except (MinerError, KeyError, TypeError, AttributeError, OSError, ValueError, IndexError) as exc:
            raise ValueError(f"归档核对失败 {name}，{exc}") from exc
        if "dependency_edges" not in results[name]:
            raise ValueError(f"验收归档缺少依赖记录 {name}/dependencies.json")
    return results


def evidence_table(root, results):
    lines = [
        "## 归档核对",
        "",
        EVIDENCE_INTRO,
        "",
        EVIDENCE_HEADER,
        "| --- | ---: | ---: | --- | --- |",
    ]
    total = 0
    for name, result in results.items():
        case = root / "examples" / name
        prefix = f"../verified/{name}"
        manifest = (f"[已核对]({prefix}/manifest.json)"
                    if result["manifest"] == "passed" else "未提供")
        total += result["targets"]
        entry = "README.md" if (case / "README.md").is_file() else "case.json"
        lines.append(f"| [{name}](../examples/{name}/{entry}) | {result['blocks']} | "
                     f"[{result['targets']}]({prefix}/receipt.json) | "
                     f"[Lean]({prefix}/Solution.lean) | {manifest} |")
    lines.extend(["", f"本表共 {len(results)} 个案例，{total} 项验收目标。"])
    return "\n".join(lines)


def evidence(root, cases):
    """Generate receipt links and counts only after checking the local proof artifacts."""
    return evidence_table(root, checked_archives(root, cases))


def unfenced_lines(text):
    """Skip fenced examples when reading journal links and generated tables."""
    fence = None
    for line in text.splitlines():
        if fence:
            if re.fullmatch(r" {0,3}" + fence[0] + "{" + str(len(fence)) + r",}\s*", line):
                fence = None
            continue
        start = re.match(r" {0,3}(`{3,}|~{3,})", line)
        if start:
            fence = start[1]
            continue
        yield line


def local_links(directory, text):
    """Read the journal's inline links, ignoring examples and external URLs."""
    for line in unfenced_lines(text):
        line = re.sub(r"(`+).+?\1", "", line)
        for raw in re.finditer(r'\[[^\]]*\]\((?:<([^>]+)>|([^\s)]+))(?:\s+"[^"]*")?\)', line):
            link = raw[1] or raw[2]
            url = urlsplit(link)
            if not (url.scheme or url.netloc) and url.path:
                yield link, (directory / unquote(url.path)).resolve()


def check_links(root, directory, text):
    for link, path in local_links(directory, text):
        if not path.is_relative_to(root) or not path.exists():
            raise ValueError(f"无效的项目链接 {link}")


def read_history(notes, index, changelog, day):
    """Check the batch IDs and dates displayed to readers, as well as the filenames."""
    history = []
    for path in notes.glob("*.md"):
        if path.name == "README.md":
            continue
        match = NOTE.fullmatch(path.name)
        if not match or path.is_symlink() or not path.is_file():
            raise ValueError(f"无法识别日志文件 {path.name}")
        stamp, number = match.groups()
        date.fromisoformat(stamp)
        history.append((stamp, int(number), path.name))
    history.sort()
    if [i for _, i, _ in history] != list(range(1, len(history) + 1)):
        raise ValueError("已有批次不连续或编号重复")
    if history and day < history[-1][0]:
        raise ValueError("新加坡日期早于最新批次，请核对系统时间")
    expected = [(stamp, f"{i:02d}", name) for stamp, i, name in history]
    rows = [(m[2], m[3], m[4]) for m in INDEX_ROW.finditer(index)]
    summary, stamp = [], None
    for line in changelog.splitlines():
        if line.startswith("## "):
            stamp = line[3:]
        if line.startswith("- ["):
            item = re.fullmatch(r"- \[(\d+) · [^\]]+\]\(updates/([^)]+)\) \S.*", line)
            if not item:
                raise ValueError(f"无法识别更新摘要 {line}")
            summary.append((stamp, item[1], item[2]))
    if rows != expected or summary != expected[::-1]:
        raise ValueError("旧记录和索引不一致，请先核对已有批次")
    documents = {}
    for stamp, number, name in expected:
        detail = (notes / name).read_text(encoding="utf-8")
        if not re.match(rf"^# (?:{stamp} · )?{number} · \S", detail):
            raise ValueError(f"详记标题与文件名不一致 {name}")
        documents[name] = detail
    return documents


def with_followups(notes, index, documents):
    """Link each indexed note to later notes that explicitly cite it. Keep originals intact."""
    older = {}
    for number, (name, text) in enumerate(documents.items(), 1):
        for path in {path for _, path in local_links(notes, text)}:
            if path in older:
                older[path].append(f"[{number:02d}]({name})")
        older[notes / name] = []

    def update(row):
        links = older[notes / row[4]]
        return row[1] + ("　后续引用 " + "、".join(links) if links else "")

    return INDEX_ROW.sub(update, index)


def with_cases(notes, index, documents):
    """Group explicit links by archive, with each batch listed at most once per case."""
    if CASES_START not in index and CASES_END not in index:
        return index  # Older indexes can still be read and updated.
    before, _, tail = index.partition(CASES_START)
    table_area, end, after = tail.partition(CASES_END)
    if not end or index.count(CASES_START) != 1 or index.count(CASES_END) != 1:
        raise ValueError("按案例查阅的起止标记不完整或重复")
    if any(line.strip() and not line.startswith("| ") for line in table_area.splitlines()):
        raise ValueError("按案例查阅的标记内有表格外的正文，请核对起止位置")
    root = notes.parent
    rows = {}
    for filename, detail in reversed(documents.items()):
        for _, path in local_links(notes, detail):
            if not path.is_relative_to(root):
                continue
            parts = path.relative_to(root).parts
            if len(parts) < 2 or parts[0] not in {"examples", "verified"}:
                continue
            key = parts[1]
            if not re.fullmatch(r"[a-z][a-z0-9_-]*", key):
                continue
            mentions = rows.setdefault(key, {})
            direct = parts == ("verified", key, "receipt.json")
            mentions[filename] = direct or mentions.get(filename, False)

    table = ["| 案例 | 回执 | 引用回执的批次 | 其他相关批次 |", "| --- | --- | --- | --- |"]
    for key, mentions in sorted(rows.items()):
        if not any(mentions.values()):
            continue
        case = root / "examples" / key
        title = key
        spec = case / "case.json"
        if spec.is_file() and spec.resolve().is_relative_to(root):
            data = json.loads(spec.read_text(encoding="utf-8"))
            if isinstance(data, dict) and isinstance(data.get("title"), str):
                label = data["title"].strip()
                if label and not re.search(r"[\r\n\[\]|<>`\\]", label):
                    title = label
        page = next((name for name in ("README.md", "case.json")
                     if (case / name).is_file() and (case / name).resolve().is_relative_to(root)), None)
        case_link = f"[{title}](../examples/{key}/{page})" if page else key
        receipt = f"[{key}](../verified/{key}/receipt.json)"
        columns = ["、".join(f"[{NOTE.fullmatch(name)[2]}]({name})"
                            for name, direct in mentions.items() if direct == group) or "—"
                   for group in (True, False)]
        table.append(f"| {case_link} | {receipt} | {columns[0]} | {columns[1]} |")
    return before + CASES_START + "\n\n" + "\n".join(table) + "\n\n" + CASES_END + after


def record(root, *, slug, title, topic, summary, body, cases=(), dry_run=False, now=None):
    """Return (path, note, summary line). Serialize writers on macOS and Linux."""
    if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", slug):
        raise ValueError("文件短名只支持小写字母、数字和连字符")
    for field in (title, topic, summary):
        if not field.strip() or len(field.splitlines()) != 1 or field != field.strip():
            raise ValueError("标题、主题和摘要应各占一行，首尾不留空格")
    if re.search(r"[\[\]]", title + topic) or not body.strip():
        raise ValueError("标题和主题不能含方括号，正文不能为空")
    root = root.resolve()
    notes = root / "updates"
    if cases:
        body = body.rstrip() + "\n\n" + evidence(root, cases)
    check_links(root, notes, body)
    check_links(root, root, summary)
    index, changelog = notes / "README.md", root / "CHANGELOG.md"
    lock = os.open(notes, os.O_RDONLY)
    try:
        fcntl.flock(lock, fcntl.LOCK_EX)
        day = (now or datetime.now(SINGAPORE)).astimezone(SINGAPORE).date().isoformat()
        old = index.read_text(encoding="utf-8")
        log = changelog.read_text(encoding="utf-8")
        documents = read_history(notes, old, log, day)
        recorded_history(documents, old, log)
        number = f"{len(documents) + 1:02d}"
        note = notes / f"{day}-{number}-{slug}.md"
        heading = f"{day} · {number} · {title}"
        detail = f"# {heading}\n\n{body.strip()}\n"
        entry = f"- [{number} · {topic}](updates/{note.name}) {summary}\n"
        section = f"## {day}\n\n"
        first = re.search(r"^## \d{4}-\d\d-\d\d\n\n", log, re.M)
        if not first:
            raise ValueError("找不到更新日志的日期分组")
        if first.group() == section:
            new_log = log[:first.end()] + entry + log[first.end():]
        else:
            new_log = log[:first.start()] + section + entry + "\n" + log[first.start():]
        new_index = old.rstrip("\n") + f"\n- [{heading}]({note.name})\n"
        documents[note.name] = detail
        new_index = with_followups(notes, new_index, documents)
        new_index = with_cases(notes, new_index, documents)
        detail += footer(root, documents, new_index, new_log)
        if not dry_run:
            # Stage all files before publishing. Never overwrite an existing note.
            with TemporaryDirectory(dir=notes) as temporary:
                staging = Path(temporary)
                for path, content in ((index, new_index), (changelog, new_log), (note, detail)):
                    (staging / path.name).write_text(content, encoding="utf-8")
                backup = staging / "previous-index"
                os.link(index, backup)
                os.link(staging / note.name, note)
                try:
                    (staging / index.name).replace(index)
                    (staging / changelog.name).replace(changelog)
                except OSError:
                    backup.replace(index)
                    note.unlink()
                    raise
        return note, detail, entry
    finally:
        os.close(lock)


def main():
    parser = argparse.ArgumentParser(description="新增一份 Markdown 详记并同步 Math Miner 两份索引。")
    parser.add_argument("slug", help="文件短名，如 erdos-733-lower")
    parser.add_argument("--title", required=True, help="详记标题")
    parser.add_argument("--topic", required=True, help="摘要主题")
    parser.add_argument("--summary", required=True, help="一句话摘要")
    parser.add_argument("--body", type=Path, help="不含一级标题的 UTF-8 正文，默认从标准输入读取")
    parser.add_argument("--case", action="append", dest="cases", default=[], metavar="ID",
                        help="核对该案例的验收归档并追加回执表，可重复指定")
    parser.add_argument("--dry-run", action="store_true", help="预览拟新增的内容，不写文件")
    args = vars(parser.parse_args())
    try:
        source = args.pop("body")
        body = source.read_text(encoding="utf-8") if source else sys.stdin.read()
        note, detail, entry = record(ROOT, body=body, **args)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    if args["dry_run"]:
        print(entry + "\n" + detail, end="")
    else:
        print(note.relative_to(ROOT))


if __name__ == "__main__":
    main()
