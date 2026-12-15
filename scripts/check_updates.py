"""Check the Markdown journal and optionally compare it with a local Git revision."""

import argparse
from datetime import datetime
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from scripts.update_snapshot import check_latest
from scripts.record_update import (
    EVIDENCE_HEADER, EVIDENCE_INTRO, NOTE, ROOT, SINGAPORE, check_links, checked_archives, evidence_table,
    local_links, read_history, unfenced_lines, with_cases, with_followups,
)


def git(root, *args):
    result = subprocess.run(["git", "--no-optional-locks", *args], cwd=root, capture_output=True)
    if result.returncode:
        raise ValueError("Git 核对失败，" + os.fsdecode(result.stderr).strip())
    return os.fsdecode(result.stdout)


def check_git_root(root):
    if Path(git(root, "rev-parse", "--show-toplevel").rstrip("\n")).resolve() != root:
        raise ValueError("项目目录与 Git 仓库根目录不符")


def index_entries(repo):
    # ls-files gives intent-to-add paths the same blob as a staged empty file.
    flags = ("diff", "--cached", "--no-ext-diff", "--no-textconv", "--no-renames", "--name-only", "-z")
    visible = set(git(repo, *flags, "--ita-visible-in-index").split("\0"))
    pending = visible - set(git(repo, *flags, "--ita-invisible-in-index").split("\0"))
    return [row for row in git(repo, "ls-files", "--stage", "-z").split("\0")
            if row and row.partition("\t")[2] not in pending]


def copy_index(repo, index, destination):
    """Read staged bytes without checking out files or running Git filters."""
    files = []
    for row in index:
        meta, path = row.split("\t", 1)
        mode, oid, stage = meta.split()
        name = Path(path)
        if stage != "0":
            raise ValueError(f"暂存区有尚未合并的文件 {path}")
        if (mode not in {"100644", "100755"} or name.is_absolute() or ".." in name.parts
                or not re.fullmatch("[a-f0-9]{40}|[a-f0-9]{64}", oid)):
            raise ValueError(f"暂存区只能核对项目内的普通文件 {path}")
        files.append((name, oid.encode("ascii")))
    with subprocess.Popen(["git", "--no-optional-locks", "--no-replace-objects", "cat-file", "--batch"],
                          cwd=repo, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          env={**os.environ, "GIT_NO_LAZY_FETCH": "1"}) as reader:
        for name, oid in files:
            reader.stdin.write(oid + b"\n")
            reader.stdin.flush()
            info = reader.stdout.readline().split()
            if len(info) != 3 or info[:2] != [oid, b"blob"]:
                raise ValueError(f"暂存区缺少本地文件内容 {name}")
            target = destination / name
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as stream:
                remaining = int(info[2])
                while remaining:
                    chunk = reader.stdout.read(min(remaining, 1024 * 1024))
                    if not chunk:
                        raise ValueError(f"暂存文件读取不完整 {name}")
                    stream.write(chunk)
                    remaining -= len(chunk)
            if reader.stdout.read(1) != b"\n":
                raise ValueError(f"暂存文件边界错误 {name}")
        reader.stdin.close()
        if reader.wait():
            raise ValueError("Git 读取暂存文件失败")


def compare(root, revision, documents, *, staged_repo=None):
    """Read paths from Git, and resolve journal links in the snapshot being checked."""
    repo = staged_repo or root
    check_git_root(repo)
    tree = git(repo, "rev-parse", "--verify", "--end-of-options", revision + "^{tree}").strip()

    def paths(*args):
        return {Path(name) for name in git(repo, *args).split("\0") if name}

    base = paths("ls-tree", "-r", "-z", "--name-only", tree, "--", "updates", "verified")
    options = ["--cached", "--ita-invisible-in-index"] if staged_repo else []
    changed = paths("diff", *options, "--no-ext-diff", "--no-textconv", "--no-renames",
                    "--name-only", "-z", tree, "--", ".")
    if not staged_repo:
        changed |= paths("ls-files", "-z", "--others", "--exclude-standard")
    prior = {p for p in base if p.parent == Path("updates") and NOTE.fullmatch(p.name)}
    overwritten = sorted(prior & changed)
    if overwritten:
        raise ValueError(f"原有详记发生变更 {overwritten[0]}，请另写一批并链接原记录")
    added = [name for name in documents if Path("updates", name) not in prior]
    missing = [name for name in added if Path("updates", name) not in changed]
    if missing:
        raise ValueError(f"Git 未列出新增详记 {missing[0]}，请核对忽略规则")
    work = sorted(p for p in changed if p.parts[0] != "updates" and p != Path("CHANGELOG.md")
                  and (p.parts[0] in {"math_miner", "scripts", "examples", "verified", "docs", "tests"}
                       or p.suffix in {".md", ".lean", ".py"}))
    if work and not added:
        raise ValueError(f"存在项目改动但没有新增详记，例如 {work[0]}")
    links = {path for name in added for _, path in local_links(root / "updates", documents[name])}
    for path in work:
        if path.match("verified/*/receipt.json") and path not in base and root / path not in links:
            raise ValueError(f"新详记未引用新增验收回执 {path}")
    return len(added), len(work)


def audit_catalog(root, results):
    """Check that the proof, receipt and target count in each catalog row agree."""
    catalog = root / "verified" / "README.md"
    if not catalog.exists():
        return ""
    seen = set()
    for row in unfenced_lines(catalog.read_text(encoding="utf-8")):
        if not row.startswith("| ["):
            continue
        links = [path for _, path in local_links(catalog.parent, row)]
        if len(links) != 3:
            raise ValueError(f"verified/README.md 的案例行链接不完整 {row}")
        case, proof, receipt = links
        key = receipt.parent.name
        folder = catalog.parent / key
        expected = root / "examples" / key
        count = re.search(r"\|\s*(\d+)\s*\|\s*$", row)
        if (key in seen or key not in results or case not in (expected / "README.md", expected / "case.json")
                or not case.is_file() or proof != folder / "Solution.lean" or receipt != folder / "receipt.json"
                or not count or int(count[1]) != results[key]["targets"]):
            raise ValueError(f"verified/README.md 的案例链接或目标数不一致，或案例重复 {key}")
        seen.add(key)
    missing = sorted(results.keys() - seen)
    if missing:
        raise ValueError(f"verified/README.md 缺少案例 {missing[0]}")
    return f"证明目录的 {len(seen)} 个案例与归档一致。"


def audit_replays(root, results):
    """Check published fresh replay metadata against the archives available offline."""
    reports = root / "docs" / "replay-imports-results.json"
    guide = reports.with_name("replay-imports.md")
    if not reports.exists() and not guide.exists():
        return ""
    data = json.loads(reports.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or not data:
        raise ValueError("空环境重放报告应为非空的案例映射")
    seen, archived = set(), 0
    for row in unfenced_lines(guide.read_text(encoding="utf-8")):
        if not row.startswith("| ["):
            continue
        paths = [path for _, path in local_links(guide.parent, row)]
        counts = re.search(r"(\d+) 个任务，(\d+) 个目标", row)
        if len(paths) != 1 or not counts:
            raise ValueError(f"空环境重放表的案例链接或计数不完整 {row}")
        key = paths[0].parent.name
        report = data.get(key)
        if key in seen or not isinstance(report, dict):
            raise ValueError(f"空环境重放报告缺失或表中有重复案例 {key}")
        seen.add(key)
        folder = root / "verified" / key
        if key in results:
            archived += 1
            stats = results[key]
            source = folder / "receipt.json"
            expected = {
                "receipt_sha256": sha256(source.read_bytes()).hexdigest(),
                "solution_sha256": sha256((folder / "Solution.lean").read_bytes()).hexdigest(),
                "manifest": stats["manifest"],
                "toolchain": json.loads(source.read_text(encoding="utf-8"))["toolchain"],
                "targets": stats["targets"],
            }
            blocks = stats["blocks"]
        else:
            # A demonstration can have a temporary export only. Verify its plan, not its bytes.
            from math_miner.plan import MinerError, Plan
            source = root / "examples" / key / "case.json"
            if not source.resolve().is_relative_to(root) or paths[0] != source:
                raise ValueError(f"空环境重放缺少归档 {key}")
            try:
                plan = Plan(source.parent)
            except MinerError as exc:
                raise ValueError(f"重放示例 {key} 读取失败，{exc}") from exc
            expected = {"targets": len(plan.target_declarations), "toolchain": plan.lean["toolchain"]}
            blocks = len(plan.blocks)
        expected.update(module="Solution", leanchecker_fresh="passed", comparator="not_run")
        digests = ("solution_sha256", "receipt_sha256", "olean_sha256")
        if (paths[0] != source or (int(counts[1]), int(counts[2])) != (blocks, expected["targets"])
                or any(type(report.get(k)) is not type(v) or report[k] != v for k, v in expected.items())
                or any(not isinstance(report.get(k), str) or not re.fullmatch("[a-f0-9]{64}", report[k])
                       for k in digests)):
            raise ValueError(f"空环境重放表、报告和归档不一致 {key}")
    if seen != data.keys():
        raise ValueError(f"空环境重放表遗漏报告 {sorted(data.keys() - seen)[0]}")
    return (f"核对 {archived} 份空环境重放报告的源码与回执摘要，"
            f"另有 {len(data) - archived} 份临时示例仅核对计划和报告格式。未读取本机编译产物。")


def audit_archives(root, documents, receipts):
    """Compare published tables to checked artifact counts without editing old notes."""
    for solution in (root / "verified").glob("*/Solution.lean"):
        if not solution.parent.name.startswith(".") and not (solution.parent / "receipt.json").is_file():
            raise ValueError(f"归档缺少验收回执 {solution.parent.name}")
    results = checked_archives(root, (p.parent.name for p in receipts))
    edges = sum(r["dependency_edges"] for r in results.values())
    tables = 0
    for name, text in documents.items():
        paragraphs = re.split(r"\n(?:[ \t]*\n)+", "\n".join(unfenced_lines(text)))
        for i, paragraph in enumerate(paragraphs):
            header = i + 1 < len(paragraphs) and paragraphs[i + 1].startswith(EVIDENCE_HEADER)
            if paragraph != EVIDENCE_INTRO and not header:
                continue
            # The writer emits a heading, the fixed intro, the table and the totals.
            section = "\n\n".join(paragraphs[max(0, i - 1):i + 3])
            keys = re.findall(r"^\| \[([a-z][a-z0-9_-]*)\]\(", section, re.M)
            if (not keys or set(keys) - results.keys() or
                    section != evidence_table(root, {k: results[k] for k in keys})):
                raise ValueError(f"{name} 的回执表与当前验收归档不一致")
            tables += 1
    targets = sum(r["targets"] for r in results.values())
    manifests = sum(r["manifest"] == "passed" for r in results.values())
    missing = sum(r["missing_locked_sources"] > 0 for r in results.values())
    return (f"离线核对 {len(results)} 个归档、{targets} 项验收目标和 {tables} 张回执表，"
            f"其中 {manifests} 个归档有文件清单，{missing} 个案例缺少本地外部源码缓存。"
            f"依赖记录共 {edges} 条直接引用。未运行 Lean。"
            + audit_catalog(root, results) + audit_replays(root, results))


def check(root, since=None, *, since_last=False, archives=False, now=None, staged=False):
    root = root.resolve()
    if not staged:
        return check_files(root, since, since_last, archives, now)
    check_git_root(root)
    if since is None and git(root, "rev-parse", "--revs-only", "HEAD").strip():
        since = "HEAD"
    index = index_entries(root)
    with TemporaryDirectory(prefix="math-miner-index-") as tmp:
        snapshot = Path(tmp).resolve()
        copy_index(root, index, snapshot)
        for relative in ("updates/README.md", "CHANGELOG.md"):
            if not (snapshot / relative).is_file():
                raise ValueError(f"暂存区缺少 {relative}")
        try:
            report = check_files(snapshot, since, since_last, archives, now, staged_repo=root)
        except (ValueError, OSError) as exc:
            raise ValueError("暂存区核对失败，" + str(exc).replace(str(snapshot) + os.sep, "")) from exc
        if index != index_entries(root):
            raise ValueError("检查期间暂存区发生变化，请重新核对")
        return "仅检查 Git 暂存区。" + report


def check_files(root, since, since_last, archives, now, *, staged_repo=None):
    notes = root / "updates"
    index = (notes / "README.md").read_text(encoding="utf-8")
    log = (root / "CHANGELOG.md").read_text(encoding="utf-8")
    day = (now or datetime.now(SINGAPORE)).astimezone(SINGAPORE).date().isoformat()
    documents = read_history(notes, index, log, day)
    if index != with_followups(notes, index, documents):
        raise ValueError("目录中的后续引用与详记不一致")
    if index != with_cases(notes, index, documents):
        raise ValueError("按案例查阅表与详记中的项目链接不一致")
    check_links(root, notes, index)
    check_links(root, root, log)
    links = set()
    for name, detail in documents.items():
        try:
            check_links(root, notes, detail)
        except ValueError as exc:
            raise ValueError(f"{name} 中有{exc}") from exc
        links.update(path for _, path in local_links(notes, detail))
    receipts = sorted((root / "verified").glob("*/receipt.json"))
    for receipt in receipts:
        if receipt not in links:
            raise ValueError(f"详记未引用验收回执 {receipt.relative_to(root)}")
    message = f"已核对 {len(documents)} 批详记、两份索引和 {len(receipts)} 份回执链接。"
    if archives:
        message += audit_archives(root, documents, receipts)
    if since_last:
        check_latest(root, documents, index, log)
        message += "项目文件与最近一批记录相符。"
    if since is not None:
        added, work = compare(root, since, documents, staged_repo=staged_repo)
        message += f"对比 {since}，有 {work} 个项目文件变动，新增 {added} 批详记。"
    return message


def main():
    parser = argparse.ArgumentParser(description="核对 Math Miner 更新日志，无需编译 Lean。")
    parser.add_argument("--since", metavar="REV", help="对比指定的本地 Git 版本与工作目录或暂存区")
    parser.add_argument("--staged", action="store_true", help="检查 Git 暂存区，有提交历史时默认对比 HEAD")
    parser.add_argument("--since-last", action="store_true", help="核对自最近一批详记以来的变动，无需 Git")
    parser.add_argument("--archives", action="store_true", help="离线核对归档、回执表、证明目录和重放报告，不执行 Lean")
    args = parser.parse_args()
    try:
        print(check(ROOT, args.since, staged=args.staged, since_last=args.since_last, archives=args.archives))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
