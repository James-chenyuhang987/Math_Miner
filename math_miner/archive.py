"""Compare an exported release with the current case, independently of Lake."""

from __future__ import annotations

from collections import Counter
from contextvars import ContextVar
from pathlib import Path

from .lean import render_submission
from .plan import MinerError, PaperPlan, Plan, identifier, load_json
from .sources import sha
from .workspace import Workspace, checksum


_parents = ContextVar("import_parents", default=())


def require_equal(actual, expected, label):
    if actual != expected:
        raise MinerError(f"Archive mismatch: {label}")


def read_terms(plan, proof_dir=None):
    if proof_dir is None:
        proof_dir = plan.root / "proofs"
    terms = {}
    for key in plan.block_order:
        block = load_json(proof_dir / f"{key}.json")
        if not isinstance(block, dict) or set(block) != set(plan.blocks[key]["declarations"]):
            raise MinerError(f"Incorrect proof declarations in block {key}")
        if not all(isinstance(term, str) and term.strip() for term in block.values()):
            raise MinerError(f"Missing proof term in block {key}")
        terms.update(block)
    return terms


def check_archive(case: Path, archive: Path, run: Path | None = None, *, require_manifest=False):
    """Check reproducibility of bytes, not soundness or authenticity of an untrusted receipt."""
    return _check_archive(Plan(case), archive, run, require_manifest=require_manifest)


def _check_archive(plan, archive, run=None, *, require_manifest=False):
    if plan.open_gaps:
        raise MinerError("The active blueprint has unresolved gaps.")
    receipt = load_json(archive / "receipt.json")
    terms = read_terms(plan)
    solution = render_submission(plan, terms).encode("utf-8")
    require_equal((archive / "Solution.lean").read_bytes(), solution, "regenerated Solution.lean")
    method = receipt["method"]
    if method not in ("lean-kernel-and-axiom-audit", "comparator"):
        raise MinerError(f"Unsupported verification method: {method}")
    fields = {
        "status": "verified", "toolchain": plan.lean["toolchain"],
        "targets": [plan.declarations[key]["name"] for key in plan.target_declarations],
        "solution_sha256": sha(solution),
        "challenge_sha256": sha(render_submission(plan).encode("utf-8")),
    }
    if "mathlib" in plan.lean:
        fields["mathlib"] = plan.lean["mathlib"]
    if plan.module_lock:
        fields["module_lock_sha256"] = checksum(plan.root / plan.module_lock)
    if plan.statement_check:
        fields["statement_check_sha256"] = checksum(plan.root / plan.statement_check)
    if plan.target_spec:
        fields["target_spec_sha256"] = checksum(plan.root / plan.target_spec)
        fields["target_contracts"] = plan.target_contracts
    # The first release format lacked the per-check record and an independent target contract.
    legacy = "checks" not in receipt
    if not legacy or plan.target_spec or plan.module_lock or method == "comparator":
        fields["checks"] = {
            "proof_and_axioms": "passed",
            "target_contract": "passed" if plan.target_spec else "not_configured",
            "statement_check": "passed" if plan.statement_check else "not_configured",
            "comparator": "passed" if method == "comparator" else "not_run",
        }
    for field in set(fields) | {"target_contracts", "module_lock_sha256", "target_spec_sha256",
                                 "mathlib", "statement_check_sha256"}:
        require_equal(receipt.get(field), fields.get(field), f"receipt.{field}")
    graphs = []
    for folder in (plan.root, plan.root / "paper"):
        if (folder / "case.json").is_file():
            graph = plan if folder == plan.root else PaperPlan(folder)
            path = folder / "PROOF_GRAPH.md"
            if path.is_file() or folder != plan.root:
                require_equal(path.read_text(encoding="utf-8"), graph.proof_graph(), str(path))
                graphs.append(str(path.relative_to(plan.root)))
    has_manifest = (archive / "manifest.json").exists()
    if has_manifest or require_manifest:
        from .release import check_manifest
        check_manifest(plan, archive)
    # A preliminary export has no trace until Lean re-elaborates the terms.
    # Older releases can have a complete graph without a manifest.
    trace_status = {}
    trace_path = archive / "dependencies.json"
    if trace_path.exists() or trace_path.is_symlink():
        from .trace import check_trace
        if not trace_path.is_file() or trace_path.is_symlink():
            raise MinerError("Expected a regular file for dependencies.json.")
        trace_status["dependency_edges"] = check_trace(plan, load_json(trace_path), fields["solution_sha256"])
    if run is not None:
        current = Workspace(run)
        require_equal(load_json(current.root / f"verification-{method}.json"), receipt, "run receipt")
        require_equal((current.project / "Solution.lean").read_bytes(), solution, "run Solution.lean")
        with current.database() as db:
            require_equal(current.verified_terms(db, current.plan.block_order), terms, "verified proof terms")
        from .release import input_hashes
        require_equal(input_hashes(current.plan), input_hashes(plan), "frozen input files")
    return {
        **trace_status,
        "consistency": "passed", "legacy_receipt": legacy, "compilation": "not_run",
        "targets": len(plan.target_declarations), "blocks": len(plan.blocks),
        "coverage": dict(Counter(d["coverage"] for d in plan.declarations.values())),
        "proof_terms": len(terms), "graphs": graphs, "run_checked": run is not None,
        "manifest": "passed" if has_manifest else "absent",
        "missing_locked_sources": len(plan.missing_modules),
    }


def validate_ids(declarations):
    if not isinstance(declarations, list) or not declarations:
        raise MinerError("Expected a nonempty list of distinct declaration IDs.")
    for key in declarations:
        identifier(key, "import declaration ID")
    if len(set(declarations)) != len(declarations):
        raise MinerError("Duplicate declaration ID in verified import.")


def validate_import(spec):
    if not isinstance(spec, dict) or set(spec) != {"case", "declarations", "solution_sha256", "sha256"}:
        raise MinerError("Invalid verified import. Regenerate it with import-spec.")
    identifier(spec["case"], "import case")
    validate_ids(spec["declarations"])
    for key in ("solution_sha256", "sha256"):
        identifier(spec[key], key, "[a-f0-9]{64}")


def build_import(case, archive, declarations, *, _imports=None):
    """Render only the requested declarations and their transitive dependencies."""
    from .lean import render_declarations
    from .plan import prerequisite_closure
    validate_ids(declarations)
    source = Plan(case, _imports=_imports)
    _check_archive(source, archive)
    missing = set(declarations) - source.declarations.keys()
    if missing:
        raise MinerError(f"Unknown declarations for import: {sorted(missing)}")
    needed = prerequisite_closure(source.declaration_graph, declarations)
    ordered = [key for key in source.declaration_order if key in needed]
    terms = {**source.reused, **read_terms(source)}
    foundation = (source.root / source.foundation).read_text(encoding="utf-8")
    code = foundation.rstrip() + "\n\n" + source.lean.get("context", "") + "\n\n"
    code += render_declarations(source, ordered, terms)
    data = code.encode("utf-8")
    info = {
        "case": source.root.name, "declarations": declarations,
        "solution_sha256": checksum(archive / "Solution.lean"), "sha256": sha(data),
    }
    return info, data


def resolve_import(root, spec, lean, cache=None):
    """Share a checked slice during one load, while validating each consumer's pins."""
    source = identifier(spec["case"], "import case")
    sibling = root.parent / source
    archive = root.parent.parent / "verified" / source
    if sibling == root or sibling.resolve() != sibling or archive.resolve() != archive:
        raise MinerError(f"Expected a distinct sibling case and a local archive: {source}")
    if sibling in _parents.get():
        raise MinerError(f"Cycle in verified imports at {source}")
    upstream = load_json(sibling / "case.json")["lean"]
    for key in ("toolchain", "mathlib"):
        if upstream.get(key) != lean.get(key):
            raise MinerError(f"Incompatible {key} in verified import: {source}")
    if cache is None:
        cache = {}
    key = (sibling, archive, tuple(spec["declarations"]))
    if key in cache:
        info, data = cache[key]
    else:
        token = _parents.set(_parents.get() + (root,))
        try:
            info, data = build_import(sibling, archive, spec["declarations"], _imports=cache)
        finally:
            _parents.reset(token)
    # Even two references to the same slice may specify different expected hashes.
    require_equal(spec, info, f"verified import {source}")
    cache[key] = info, data
    return data
