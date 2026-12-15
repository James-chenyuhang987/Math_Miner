"""Optional, local Lake build reuse between trusted runs of Math Miner.

Only support modules and Foundation are eligible. Challenge, Reuse, target
checks and solutions always go through the regular fresh build and proof queue.
"""

from __future__ import annotations

import hashlib
import platform
import shutil
from pathlib import Path

from .plan import MinerError, load_json

VERSION = 1
LIB = (".trace", ".olean", ".ilean", ".ir", ".olean.private", ".olean.server")
IR = (".c", ".bc")


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def environment(project, plan):
    return {
        "version": VERSION,
        "toolchain": plan.lean["toolchain"],
        "system": platform.system(),
        "architecture": platform.machine(),
        "mathlib": plan.lean.get("mathlib"),
        "packages": load_json(project / "lake-manifest.json")["packages"] if "mathlib" in plan.lean else [],
    }


def sources(plan):
    return {"Foundation": Path("Foundation.lean"), **plan.modules}


def artifacts(path):
    """Only copy known Lake outputs. Setup JSON has run-specific absolute import paths."""
    stem = path.with_suffix("")
    for directory, suffixes in (("lib/lean", LIB), ("ir", IR)):
        for suffix in suffixes:
            file = Path(directory) / (str(stem) + suffix)
            yield file
            if suffix != ".trace":
                yield Path(str(file) + ".hash")


def regular(root, path):
    file = root / path
    return file.is_file() and file.resolve() == file


def make_index(project, plan, restored=None):
    """Record the transitive imports from the compiler's own module setup."""
    project = project.resolve()
    build = project / ".lake/build"
    local = sources(plan)
    records = {}
    for name, path in local.items():
        deps = None
        setup = Path("ir") / path.with_suffix(".setup.json")
        if regular(build, setup):
            info = load_json(build / setup)
            if info.get("name") == name and isinstance(info.get("importArts"), dict):
                deps = sorted(local.keys() & info["importArts"].keys())
        elif restored and name in restored:
            # Lake accepts some complete cached builds without writing setup again.
            deps = restored[name]["dependencies"]
        if deps is None:
            continue
        files = {p.as_posix(): digest(build / p) for p in artifacts(path) if regular(build, p)}
        if not all(("lib/lean/" + path.with_suffix(ext).as_posix()) in files for ext in (".trace", ".olean")):
            continue
        records[name] = {"source": digest(project / path), "dependencies": deps, "files": files}
    return {"environment": environment(project, plan), "modules": records}


def compatible_modules(project, plan, source, index):
    if index.get("environment") != environment(project, plan):
        raise MinerError("Incompatible build seed. Check platform, toolchain and package manifest.")
    previous = index["modules"]
    selected = {}
    reasons = {}
    build = source / ".lake/build"
    for name, path in sources(plan).items():
        record = previous.get(name)
        if not record:
            reasons[name] = "missing"
            continue
        if record["source"] != digest(project / path):
            reasons[name] = "source_changed"
            continue
        allowed = {p.as_posix() for p in artifacts(path)}
        files = record["files"]
        if (not files.keys() <= allowed
                or not all(("lib/lean/" + path.with_suffix(ext).as_posix()) in files
                           for ext in (".trace", ".olean"))):
            raise MinerError(f"Invalid file list in build seed for {name}.")
        if not all(regular(build, p) and digest(build / p) == expected for p, expected in files.items()):
            reasons[name] = "artifact_changed"
            continue
        selected[name] = record
    while True:
        excluded = [name for name, rec in selected.items() if set(rec["dependencies"]) - selected.keys()]
        if not excluded:
            break
        for name in excluded:
            reasons[name] = "dependency_changed"
            del selected[name]
    return selected, reasons


def restore(project, plan, seed_run):
    source = seed_run.project
    index_file = seed_run.root / "build-seed.json"
    recorded = load_json(seed_run.root / "snapshot.json").get(index_file.name)
    if not recorded or not index_file.is_file() or digest(index_file) != recorded:
        raise MinerError("The previous run has no intact build index. Prepare a fresh run to enable build reuse.")
    selected, reasons = compatible_modules(project, plan, source, load_json(index_file))
    before, after = source / ".lake/build", project / ".lake/build"
    total = 0
    for record in selected.values():
        for rel, expected in record["files"].items():
            destination = after / rel
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(before / rel, destination)
            if digest(destination) != expected:
                raise MinerError(f"Build artifact changed during copy: {rel}")
            total += destination.stat().st_size
    return selected, {"copied": sorted(selected), "skipped": reasons, "bytes": total}
