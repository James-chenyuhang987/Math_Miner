"""Preflight a refinement against the frozen parent without editing the active queue."""

from __future__ import annotations

import copy
import json

from . import lean
from .plan import (MinerError, Plan, by_id, dependency_order, identifier,
                   prerequisite_closure)
from .workspace import Workspace, checksum


def validate_split(base, proposal):
    if not isinstance(proposal, dict) or set(proposal) != {"parent", "helpers", "uses", "proof"}:
        raise MinerError("Specify exactly parent, helpers, uses and proof.")
    parent = identifier(proposal["parent"], "parent declaration")
    if parent not in base.owners:
        raise MinerError("The split parent must be an existing non-reuse declaration.")
    if not isinstance(proposal["proof"], str) or not proposal["proof"].strip():
        raise MinerError("Supply the Lean proof that composes the proposed helper statements.")
    if not isinstance(proposal["helpers"], list) or not proposal["helpers"]:
        raise MinerError("Provide at least one helper.")
    helpers = by_id(proposal["helpers"], "helper")
    ancestors = prerequisite_closure(base.declaration_graph, base.declaration_graph[parent])
    graph = {}
    for key, helper in helpers.items():
        if set(helper) != {"id", "name", "signature", "statement", "argument", "requires"}:
            raise MinerError(f"Invalid helper fields for {key}")
        if key in base.declarations or key in base.blocks or key in base.nodes:
            raise MinerError(f"Reusing an existing ID in split: {key}")
        if not all(isinstance(helper[k], str) and helper[k].strip()
                   for k in ("name", "signature", "statement", "argument")):
            raise MinerError(f"Missing helper description or signature: {key}")
        required = helper["requires"]
        if (not isinstance(required, list) or len(set(required)) != len(required)
                or not set(required) <= helpers.keys() | ancestors):
            raise MinerError(f"Invalid prerequisites for {key}. Use helpers or parent ancestors.")
        graph[key] = [name for name in required if name in helpers]
    uses = proposal["uses"]
    if (not isinstance(uses, list) or not uses or len(set(uses)) != len(uses)
            or not set(uses) <= helpers.keys()):
        raise MinerError("uses must list distinct direct helpers of the parent.")
    dependency_order(graph, "split")
    if dangling := helpers.keys() - prerequisite_closure(graph, uses):
        raise MinerError(f"Helpers have no path to the parent: {sorted(dangling)}")
    return parent, helpers


def refined_plan(base, proposal):
    parent, helpers = validate_split(base, proposal)
    case = copy.deepcopy(base.case)
    lean_plan = case["lean"]
    node = next(n for n in case["nodes"] if n["id"] == base.declarations[parent]["node"])
    node.setdefault("proof_dependencies", []).extend(proposal["uses"])
    for key, helper in helpers.items():
        dependencies = [d if d in helpers else base.declarations[d]["node"] for d in helper["requires"]]
        if node["id"] in dependencies:
            raise MinerError(f"Split helper {key} cannot require a sibling of its parent node.")
        case["nodes"].append({
            "id": key, "kind": "lemma", "statement": helper["statement"],
            "argument": helper["argument"], "source": copy.deepcopy(node["source"]),
            "statement_dependencies": list(node.get("statement_dependencies", [])),
            "proof_dependencies": list(dict.fromkeys(dependencies)),
        })
        lean_plan["declarations"].append({
            "id": key, "node": key, "name": helper["name"], "signature": helper["signature"],
            "requires": helper["requires"], "coverage": "new",
        })
        lean_plan["blocks"].append({"id": key, "declarations": [key]})
    candidate = Plan(base.root, case, frozen=True)
    if candidate.target_declarations != base.target_declarations:
        raise MinerError("A split must preserve the original target declarations.")
    return candidate


def composition_source(plan, proposal):
    """Only this ephemeral diagnostic may assume the upstream and new statements."""
    parent = proposal["parent"]
    helpers = {h["id"] for h in proposal["helpers"]}
    upstream = prerequisite_closure(plan.declaration_graph, plan.declaration_graph[parent])
    assumed = [k for k in plan.declaration_order if k in upstream and k not in plan.reused]
    decl = plan.declarations
    statements = "\n\n".join(
        f'axiom {decl[key]["name"]} {decl[key]["signature"].strip()}' for key in assumed)
    parent_name = json.dumps(decl[parent]["name"])
    required = json.dumps([decl[key]["name"] for key in proposal["uses"]])
    helper_names = json.dumps(sorted(decl[k]["name"] for k in helpers))
    permitted = json.dumps(plan.lean.get("permitted_axioms", []) + [decl[key]["name"] for key in assumed])
    source = "import Reuse\nimport Lean\n\n" + plan.lean.get("context", "") + "\n\n" + statements + "\n\n"
    source += lean.render_declarations(plan, [parent], {parent: proposal["proof"]})
    return source + f"""
open Lean Elab Command in
run_cmd liftTermElabM do
  let toName := fun (s : String) => (s.splitOn ".").foldl Name.str Name.anonymous
  let parent ← getConstInfo (toName {parent_name})
  let helpers : List String := {helper_names}
  let permitted : List String := {permitted}
  let required : List String := {required}
  let used := (← Lean.collectAxioms parent.name).toList.map (·.toString)
  for name in used do
    unless permitted.contains name do
      throwError ("Unpermitted assumption in composition: " ++ name)
  for name in helpers do
    let info ← getConstInfo (toName name)
    unless ← Meta.isProp info.type do
      throwError ("A helper must be a proposition: " ++ name)
    if ← Meta.withTransparency .all (Meta.isDefEq info.type parent.type) then
      throwError ("A helper just restates its parent: " ++ name)
    if required.contains name && !used.contains name then
      throwError ("Parent proof never uses the proposed helper: " ++ name)
    if !required.contains name && used.contains name then
      throwError ("Add directly used helper to uses: " ++ name)
"""


def split_run(run, proposal, destination=None):
    revision = {"base_run": str(run.root), "base_sha256": checksum(run.root / "snapshot.json"),
                "proposal": proposal}
    if destination is not None and destination.exists():
        raise MinerError(f"Run directory already exists: {destination}")
    candidate = refined_plan(run.plan, proposal)
    lean.check_lean_source(run.project, composition_source(candidate, proposal))
    Workspace.check_base(revision)
    result = {"preflight": "passed", "parent": proposal["parent"], "verification": "not_run",
              "assumed_helpers": [helper["id"] for helper in proposal["helpers"]],
              "base_sha256": revision["base_sha256"], "original_run_unchanged": True}
    if destination is not None:
        cache = run.project if "mathlib" in candidate.lean else None
        new = Workspace.prepare_plan(candidate, destination, cache, revision=revision)
        result.update(run=str(new.root), parent_block=new.plan.owners[proposal["parent"]])
    return result
