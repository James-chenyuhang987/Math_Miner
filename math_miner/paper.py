"""Create a reviewable paper blueprint before choosing Lean declarations."""

from pathlib import Path
from tempfile import TemporaryDirectory

from .plan import MinerError, PaperPlan, identifier, save_json


def init_blueprint(case, source, target, statement, *, title=None, lines=None, locator=None, url=None):
    identifier(target, "target ID")
    if not statement.strip():
        raise MinerError("A target statement is required.")
    case = case.resolve()
    if case.exists():
        raise MinerError(f"Case directory already exists: {case}")
    source_lines = source.read_text(encoding="utf-8").splitlines()
    first, last = lines or (1, len(source_lines))
    if not 1 <= first <= last <= len(source_lines):
        raise MinerError(f"Source lines must be between 1 and {len(source_lines)}.")
    citation = {"id": "paper", "path": "source.txt", "original_name": source.name,
                "original_lines": [first, last]}
    if locator:
        citation["locator"] = locator
    if url:
        citation["url"] = url
    draft = {
        "version": 1,
        "title": title or target,
        "sources": [citation],
        "targets": [target],
        "nodes": [{
            "id": target,
            "kind": "theorem",
            "source": {"id": "paper", "lines": [1, last - first + 1]},
            "statement": statement,
            "argument": "",
            "gaps": ["Record the proof steps and review their dependencies against the source."],
        }],
    }
    case.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".math-miner-blueprint-", dir=case.parent) as directory:
        pending = Path(directory) / "draft"
        pending.mkdir()
        (pending / "source.txt").write_text(
            "\n".join(source_lines[first - 1:last]) + "\n", encoding="utf-8"
        )
        save_json(pending / "case.json", draft)
        plan = PaperPlan(pending).summary()
        pending.rename(case)
    return {"case": str(case), **plan}
