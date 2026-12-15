"""Construct and check a portable record of a completed local Lean run."""

from __future__ import annotations

import json
from pathlib import Path
from tempfile import TemporaryDirectory

from . import lean
from .plan import MinerError, load_json, save_json
from .sources import module_path, sha
from .trace import describe, trace_command
from .workspace import Workspace, checksum


def input_hashes(plan):
    """The same names as prepare, including generated closures and locked sources.

    A clone may have no local cache. For missing modules this records the digest
    in the lock, not a claim that the external source has been downloaded.
    """
    locked = {module_path(item): item["sha256"] for item in plan.lock["modules"]} if plan.module_lock else {}
    hashes = {}
    for path in plan.input_files():
        if path in plan.generated_modules:
            digest = sha(plan.generated_modules[path])
        else:
            origin = plan.module_inputs.get(path, plan.root / path)
            digest = locked[path] if path in locked and not origin.is_file() else checksum(origin)
        hashes[path.as_posix()] = digest
    return hashes


def project_modules(plan):
    return ["Solution", *(["TargetSpec"] if plan.target_spec else []),
            "Reuse", "Foundation", *plan.modules]


def manifest(plan, archive, replayed):
    files = ["Solution.lean", "receipt.json", "history.json", "consistency.log",
             "dependencies.json", "axioms.log"]
    if replayed:
        files.append("leanchecker-modules.log")
    artifacts = {}
    for name in files:
        path = archive / name
        if path.is_symlink() or not path.is_file():
            raise MinerError(f"Manifest requires a regular local file: {name}")
        artifacts[name] = checksum(path)
    return {
        "version": 1,
        "inputs": input_hashes(plan),
        "artifacts": artifacts,
        "leanchecker": project_modules(plan) if replayed else [],
    }


def check_manifest(plan, archive):
    path = archive / "manifest.json"
    if not path.is_file() or path.is_symlink():
        raise MinerError("Missing or invalid manifest.json for the archive.")
    saved = load_json(path)
    if not isinstance(saved, dict):
        raise MinerError("Malformed archive manifest.")
    replayed = bool(saved.get("leanchecker"))
    if replayed != (archive / "leanchecker-modules.log").exists():
        raise MinerError("Manifest mismatch: leanchecker-modules.log")
    expected = manifest(plan, archive, replayed)
    for key in ("inputs", "artifacts"):
        for name, digest in expected[key].items():
            if saved.get(key, {}).get(name) != digest:
                raise MinerError(f"Manifest mismatch: {key}/{name}")
    if expected != saved:
        raise MinerError("Archive manifest mismatch: version, file list or leanchecker modules.")
    if replayed:
        log = (archive / "leanchecker-modules.log").read_text(encoding="utf-8").splitlines()
        if sorted(log) != sorted(f"replaying {name}" for name in expected["leanchecker"]):
            raise MinerError("Archive leanchecker replay log does not match the project modules.")


def public_history(run):
    """Omit free-form diagnostics and worker names, which can contain private paths."""
    entries = run.history()
    workers = {}
    for entry in entries:
        entry["worker"] = workers.setdefault(entry["worker"], f"worker-{len(workers)+1}")
        entry.pop("diagnostics", None)
    return entries


def timing(plan, entries):
    passed = {}
    events = []
    duration = 0
    for entry in entries:
        block = entry["block"]
        if block not in plan.blocks:
            raise MinerError(f"Unknown block in run history: {block}")
        start, finish = entry["started_at"], entry["finished_at"]
        if start > finish or entry["claimed_at"] > start:
            raise MinerError(f"Inconsistent timestamps in block {block}.")
        if entry["phase"] == "lean":
            events.extend([(start, 1), (finish, -1)])
            duration += entry["check_seconds"] or 0
        if entry["outcome"] == "passed":
            if block in passed or entry["phase"] != "lean":
                raise MinerError(f"Ambiguous success in block {block}.")
            passed[block] = entry
    if set(passed) != set(plan.blocks):
        raise MinerError("Verified block history is incomplete. Replay in a new run before exporting.")
    for key, parents in plan.block_graph.items():
        if any(passed[p]["finished_at"] > passed[key]["started_at"] for p in parents):
            raise MinerError(f"An upstream block was not yet checked before {key}.")
    peak = active = 0
    for _, change in sorted(events):
        active += change
        peak = max(active, peak)
    return {
        "attempts": len(entries),
        "elapsed_check_span": round(max(events)[0] - min(events)[0], 2) if events else 0,
        "cumulative_check_seconds": round(duration, 2),
        "peak_checks": peak,
    }


def inspect_proofs(run, receipt):
    """Elaborate again and inspect both local references and all transitive axioms."""
    targets = receipt["targets"]
    plan = run.plan
    with run.database() as db:
        source = lean.render_submission(plan, run.verified_terms(db, plan.block_order))
    digest = sha(source.encode("utf-8"))
    if digest != receipt["solution_sha256"]:
        raise MinerError("The current proof terms differ from the verification receipt.")
    inspect = r"""
open Lean Elab Command in
run_cmd do
  let names : List String := """ + json.dumps(targets) + r"""
  for name in names do
    let target := (name.splitOn ".").foldl Name.str Name.anonymous
    let axioms ← Lean.collectAxioms target
    IO.println ("MM_AXIOMS " ++ (toJson (name, axioms.map (·.toString))).compress)
"""
    output = lean.check_lean_source(run.project, source + lean.audit(plan, plan.declaration_order)
                                    + trace_command(plan) + inspect)
    trace = {"solution_sha256": digest, **describe(plan, output)}
    if trace["status"] != "matched":
        raise MinerError("Dependency trace needs review. Run trace RUN --strict for the affected declarations.")
    allowed = set(plan.lean.get("permitted_axioms", []))
    records = {}
    for line in output.splitlines():
        if line.startswith("MM_AXIOMS "):
            name, used = json.loads(line.removeprefix("MM_AXIOMS "))
            if (name not in targets or name in records or not isinstance(used, list)
                    or not all(isinstance(a, str) and a in allowed for a in used)):
                raise MinerError(f"Invalid Lean axiom record for {name}.")
            records[name] = used
    if set(records) != set(targets):
        raise MinerError("Missing Lean axiom records.")
    log = "".join(f"'{name}' depends on axioms: [{', '.join(records[name])}]\n" for name in targets)
    return trace, log


def replay_groups(modules):
    """Lean 4.30 treats non-fresh arguments as component-wise module prefixes."""
    known = set(modules)
    families = {}
    for name in modules:
        parts = name.split(".")
        prefixes = (".".join(parts[:i]) for i in range(1, len(parts) + 1))
        root = next(prefix for prefix in prefixes if prefix in known)
        families.setdefault(root, []).append(name)
    # Keep a whole family together, even when a single prefix covers more than four files.
    roots, group = [], []
    for root, names in families.items():
        if group and len(group) + len(names) > 4:
            yield roots, group
            roots, group = [], []
        roots.append(root)
        group.extend(names)
    if group:
        yield roots, group


def replay_modules(run):
    lines = []
    for roots, group in replay_groups(project_modules(run.plan)):
        output = lean.run_lake(run.project, "env", "leanchecker", "--verbose", *roots, timeout=300)
        done = [s.removeprefix("replaying ") for s in output.splitlines() if s.startswith("replaying ")]
        if sorted(done) != sorted(group):
            raise MinerError(f"Incomplete leanchecker replay. Expected {group}, got {done}.")
        lines.extend(f"replaying {name}\n" for name in done)
    return "".join(lines)


def replay_imports(case: Path, run_root: Path, archive: Path, *, timeout=3600):
    """Recheck a local Solution and its entire import closure in an empty Lean environment."""
    from .archive import check_archive

    if timeout <= 0:
        raise MinerError("The replay timeout must be positive.")
    run = Workspace(run_root)
    with run.verification_lock():
        status = check_archive(case, archive, run.root)
        solution = checksum(archive / "Solution.lean")
        receipt = checksum(archive / "receipt.json")
        lean.run_lake(run.project, "build", "Solution", timeout=900)
        olean = run.project / ".lake" / "build" / "lib" / "lean" / "Solution.olean"
        if not olean.is_file() or olean.is_symlink():
            raise MinerError("Expected the local Solution.olean after lake build.")
        compiled = checksum(olean)
        output = lean.run_lake(run.project, "env", "leanchecker", "--verbose", "--fresh",
                               "Solution", timeout=timeout)
        done = [s for s in output.splitlines() if s.startswith("replaying ")]
        if done != ["replaying Solution with --fresh"]:
            raise MinerError("The checker did not confirm a fresh replay of Solution.")
        if (checksum(olean) != compiled or checksum(archive / "Solution.lean") != solution
                or checksum(archive / "receipt.json") != receipt
                or check_archive(case, archive, run.root) != status):
            raise MinerError("Proof artifacts changed during the fresh replay.")
        return {
            "leanchecker_fresh": "passed",
            "module": "Solution",
            "toolchain": run.plan.lean["toolchain"],
            "targets": status["targets"],
            "manifest": status["manifest"],
            "solution_sha256": solution,
            "receipt_sha256": receipt,
            "olean_sha256": compiled,
            "comparator": "not_run",
        }


def export_archive(case: Path, run_root: Path, destination: Path, *, leanchecker=False):
    """Publish only after the case, ledger, trace and release bytes all agree."""
    from .archive import check_archive
    run = Workspace(run_root)
    if destination.is_symlink() or destination.exists():
        raise MinerError(f"Archive destination already exists: {destination}")
    destination = destination.resolve()
    if destination.is_relative_to(run.root) or destination.is_relative_to(case.resolve()):
        raise MinerError("Use a new archive directory outside the run and case.")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with run.verification_lock(), TemporaryDirectory(
            dir=destination.parent, prefix=".math-miner-export-") as temporary:
        pending = Path(temporary) / "archive"
        pending.mkdir()
        paths = [run.root / f"verification-{method}.json"
                 for method in ("comparator", "lean-kernel-and-axiom-audit")]
        verified = next((path for path in paths if path.is_file()), None)
        if verified is None:
            raise MinerError("The run has no verification receipt. Run verify first.")
        receipt = load_json(verified)
        (pending / "receipt.json").write_bytes(verified.read_bytes())
        (pending / "Solution.lean").write_bytes((run.project / "Solution.lean").read_bytes())
        status = check_archive(case, pending, run.root)
        history = public_history(run)
        stats = timing(run.plan, history)
        save_json(pending / "history.json", history)
        trace, axioms = inspect_proofs(run, receipt)
        save_json(pending / "dependencies.json", trace)
        (pending / "axioms.log").write_text(axioms, encoding="utf-8")
        if leanchecker:
            (pending / "leanchecker-modules.log").write_text(replay_modules(run), encoding="utf-8")
        summary = {
            **status, **stats,
            "manifest": "passed",
            "compilation": "passed",
            "dependencies": trace["status"],
            "edges": trace["edges"],
            "leanchecker": "passed" if leanchecker else "not_run",
            "replayed_modules": len(project_modules(run.plan)) if leanchecker else 0,
        }
        save_json(pending / "consistency.log", summary)
        save_json(pending / "manifest.json", manifest(run.plan, pending, leanchecker))
        # Compilation can take minutes. Reopen the original inputs before publication.
        check_archive(case, pending, run.root, require_manifest=True)
        if public_history(run) != history:
            raise MinerError("Run history changed during export.")
        if destination.exists() or destination.is_symlink():
            raise MinerError(f"Archive destination already exists: {destination}")
        pending.rename(destination)
    return {"archive": str(destination), **summary}
