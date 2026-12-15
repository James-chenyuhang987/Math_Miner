"""Recover missing Lean prerequisites from a complete set of candidate terms."""

from __future__ import annotations

import copy
from uuid import uuid4

from . import lean
from .archive import read_terms
from .plan import MinerError, Plan
from .sources import sha
from .trace import describe, trace_command
from .workspace import Workspace, checksum


def probe_source(plan, terms):
    """Allow forward references for one diagnostic pass, including between blocks."""
    keys = [key for key in plan.declaration_order if key not in plan.reused]
    declarations = plan.declarations
    suffix = "_mm_probe_" + uuid4().hex
    names = [declarations[key]["name"] for key in keys]
    aliases = {name: name + suffix for name in names}
    signatures = "\n\n".join(
        f'axiom {declarations[key]["name"]} {declarations[key]["signature"].strip()}' for key in keys
    )
    source = "import Reuse\nimport Lean\n\n" + plan.lean.get("context", "") + "\n\n"
    source += signatures + "\n\n" + lean.render_declarations(plan, keys, terms, aliases=aliases)
    return source + trace_command(plan, probes=aliases)


def with_prerequisites(plan, additions):
    """Keep paper dependencies and target contracts intact. Only extend Lean requires."""
    case = copy.deepcopy(plan.case)
    for declaration in case["lean"]["declarations"]:
        if extra := additions.get(declaration["id"]):
            declaration.setdefault("requires", []).extend(extra)
    return Plan(plan.root, case, frozen=True)


def discover(run, proof_dir, destination=None):
    if destination is not None and (destination.exists() or destination.is_symlink()):
        raise MinerError(f"Run directory already exists: {destination}")
    snapshot = checksum(run.root / "snapshot.json")
    plan = run.plan
    terms = read_terms(plan, proof_dir)
    raw = lean.check_lean_source(run.project, probe_source(plan, terms))
    observed = describe(plan, raw)
    additions = observed["unplanned"]
    candidate = with_prerequisites(plan, additions)

    # The first pass only estimates dependencies. Re-elaborate the entire proof
    # from Reuse, with no assumed project declarations and the original axiom policy.
    solution = lean.render_submission(candidate, terms)
    checked = lean.check_lean_source(
        run.project, solution + lean.audit(candidate, candidate.declaration_order) + trace_command(candidate)
    )
    trace = describe(candidate, checked)
    for key in ("dependencies", "type_dependencies", "unconfirmed_reuse"):
        if trace[key] != observed[key]:
            raise MinerError(f"Lean {key} changed after removing temporary declarations. Review the proofs.")
    revision = {"base_run": str(run.root), "base_sha256": snapshot,
                "add_requires": additions, "candidate_sha256": sha(solution.encode())}
    Workspace.check_base(revision)
    if terms != read_terms(plan, proof_dir):
        raise MinerError("Proof inputs changed during discovery. Run discover again.")
    result = {
        "verification": "not_run",
        "candidate_compilation": "passed",
        "candidate_sha256": revision["candidate_sha256"],
        "add_requires": additions,
        "changed_blocks": {
            key: dependencies for key, dependencies in candidate.block_graph.items()
            if set(dependencies) != set(plan.block_graph[key])
        },
        "trace": trace,
    }
    if destination is not None:
        if trace["status"] != "matched":
            raise MinerError("Unreachable declarations or unconfirmed reuse. Review discover before preparing.")
        revised = Workspace.prepare_plan(candidate, destination, revision=revision, seed_run=run)
        result["run"] = str(revised.root)
    return result
