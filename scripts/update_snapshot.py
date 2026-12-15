"""Portable working-file comparison for successive updates without a Git commit."""

import hashlib
import json
import os
import re


GROUPS = ("docs", "examples", "math_miner", "scripts", "tests", "verified")
MARKER = "<!-- math-miner-snapshot-v1 "
FOOTER = re.compile(r"\n" + re.escape(MARKER) + r"([^\n]+) -->\n\Z")
INDEX_ROW = re.compile(
    r"^(- \[([\d-]+) · (\d+) · [^\n\]]+\]\(([^)\n]+)\))(?:　后续引用 .*)?$", re.M
)


def source_files(directory):
    """Enumerate only project files. Never follow links into external trees."""
    for path in sorted(directory.iterdir()):
        if (path.name.startswith(".") or path.name == "__pycache__"
                or path.suffix in {".pyc", ".pyo", ".pyd"}):
            continue
        if path.is_symlink() or path.is_file():
            yield path
        elif path.is_dir():
            yield from source_files(path)


def file_digest(root, paths):
    state = hashlib.sha256()
    for path in paths:
        name = path.relative_to(root).as_posix()
        state.update(os.fsencode(name) + b"\0")
        if path.is_symlink():
            state.update(b"L" + hashlib.sha256(os.fsencode(os.readlink(path))).digest())
        else:
            with path.open("rb") as stream:
                state.update(b"F" + hashlib.file_digest(stream, "sha256").digest())
    return state.hexdigest()


def text_digest(value):
    data = json.dumps(value, ensure_ascii=False, sort_keys=True).encode("utf-8")
    return hashlib.sha256(data).hexdigest()


def entry_digest(index, log, count):
    """Keep historic titles and summary rows independent of editable navigation."""
    titles = [match[1] for match in INDEX_ROW.finditer(index)]
    summaries = [line for line in log.splitlines() if line.startswith("- [")]
    return text_digest([titles[:count], list(reversed(summaries))[:count]])


def snapshot(root, documents, index, log):
    files = (p for p in sorted(root.iterdir())
             if (p.suffix in {".md", ".py", ".lean"} or p.name == ".gitignore")
             and p.name != "CHANGELOG.md" and (p.is_symlink() or p.is_file()))
    result = {"root": file_digest(root, files)}
    for name in GROUPS:
        path = root / name
        if path.is_symlink() or path.is_file():
            result[name] = file_digest(root, [path])
        elif path.is_dir():
            result[name] = file_digest(root, source_files(path))
    # Include the new text in memory before publishing. Only its own footer is excluded.
    result["updates"] = text_digest(documents)
    result["indexes"] = text_digest([index, log])
    result["entries"] = entry_digest(index, log, len(documents))
    return result


def footer(root, documents, index, log):
    record = snapshot(root, documents, index, log)
    return "\n" + MARKER + json.dumps(record, sort_keys=True, separators=(",", ":")) + " -->\n"


def recorded_history(documents, index, log):
    """Check the latest recorded prefix, even after manually appended notes."""
    for last in reversed(documents):
        match = FOOTER.search(documents[last])
        if match:
            break
        if MARKER in documents[last]:
            raise ValueError(f"{last} 的文件摘要格式错误")
    else:
        return None
    saved = json.loads(match[1])
    if not isinstance(saved, dict) or "updates" not in saved:
        raise ValueError(f"{last} 的文件摘要格式错误")
    plain = {}
    for name, detail in documents.items():
        if name == last:
            plain[name] = detail[:match.start()]
            break
        plain[name] = detail
    if text_digest(plain) != saved["updates"]:
        raise ValueError(f"截至 {last} 的详记发生变动，请核对 updates 目录中的旧记录")
    if "entries" in saved and saved["entries"] != entry_digest(index, log, len(plain)):
        raise ValueError(f"截至 {last} 的历史标题或摘要发生变动，请核对 indexes 并另记更正")
    if len(plain) != len(documents):
        return None  # A manual tail is readable, but has no last-batch workspace baseline.
    return saved, plain


def check_latest(root, documents, index, log):
    prior = recorded_history(documents, index, log)
    if prior is None:
        raise ValueError("最近一批没有可用的文件摘要，可用 --since 对照 Git 版本")
    saved, plain = prior
    last = next(reversed(documents))
    actual = snapshot(root, plain, index, log)
    if "entries" not in saved:  # Older snapshots only have the full index digest.
        actual.pop("entries")
    different = sorted(k for k in saved.keys() | actual.keys() if saved.get(k) != actual.get(k))
    if different:
        raise ValueError(f"自最近一批 {last} 以来发生变动的范围为 " + "、".join(different))
