"""Identify proof candidates that can be checked again in a revised run."""

from .plan import MinerError, prerequisite_closure
from .workspace import Workspace, checksum


def environment_files(run):
    paths = set(run.plan.modules.values())
    paths.update(("Foundation.lean", "lean-toolchain", "lake-manifest.json"))
    return {
        str(path): checksum(run.project / path)
        for path in paths if (run.project / path).is_file()
    }


def declaration_changes(current, previous):
    fields = ("name", "signature", "coverage", "term", "reuse_from")
    changed = set()
    for key, declaration in current.declarations.items():
        earlier = previous.declarations.get(key)
        if (earlier is None
                or any(declaration.get(field) != earlier.get(field) for field in fields)
                or set(current.declaration_graph[key]) != set(previous.declaration_graph[key])):
            changed.add(key)
    return changed


def carry_proofs(run, previous_path):
    previous = Workspace(previous_path)
    if run.root == previous.root:
        raise MinerError("Choose a different prepared run as the proof source.")
    before = environment_files(previous)
    after = environment_files(run)
    environment_changes = sorted(key for key in before.keys() | after.keys() if before.get(key) != after.get(key))
    if run.plan.lean.get("context", "") != previous.plan.lean.get("context", ""):
        environment_changes.append("lean.context")
    if set(run.plan.lean.get("permitted_axioms", [])) != set(previous.plan.lean.get("permitted_axioms", [])):
        environment_changes.append("lean.permitted_axioms")
    changed = declaration_changes(run.plan, previous.plan)
    with previous.database() as db:
        completed = [key for key, state in previous.states(db).items() if state["state"] == "verified"]
        archived = previous.verified_terms(db, completed)
    report = {}
    worker = f"carry:{previous.root}"
    for key in run.plan.block_order:
        with run.database() as db:
            status = run.states(db)[key]
        names = run.plan.blocks[key]["declarations"]
        affected = changed & prerequisite_closure(run.plan.declaration_graph, names)
        if status["state"] == "verified":
            report[key] = {"state": "already_verified"}
        elif status["gaps"]:
            report[key] = {"state": "open_gaps", "nodes": status["gaps"]}
        elif environment_changes:
            report[key] = {"state": "environment_changed"}
        elif affected:
            report[key] = {"state": "declarations_changed", "declarations": sorted(affected)}
        elif missing := sorted(set(names) - archived.keys()):
            report[key] = {"state": "missing_prior_proof", "declarations": missing}
        elif status["waiting_for"]:
            report[key] = {"state": "waiting_for", "blocks": status["waiting_for"]}
        elif claim := run.claim(worker, block=key):
            try:
                run.submit(key, claim["token"], {name: archived[name] for name in names})
            except MinerError as error:
                run.release(key, claim["token"], "Carried proof did not pass the new run's checks.")
                report[key] = {"state": "rejected", "diagnostics": str(error)}
            else:
                report[key] = {"state": "reverified"}
        else:
            report[key] = {"state": "unavailable"}
    return {"run": str(run.root), "previous": str(previous.root),
            "environment_changes": environment_changes, "blocks": report}
