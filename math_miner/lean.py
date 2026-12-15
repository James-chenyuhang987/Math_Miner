"""Generate Lean modules and check candidate proofs with the pinned toolchain."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import NamedTemporaryFile

from .plan import MinerError, load_json, save_json


MATHLIB_URL = "https://github.com/leanprover-community/mathlib4.git"


def run_lake(root, *arguments, timeout=180):
    try:
        result = subprocess.run(
            ["lake", *arguments], cwd=root, capture_output=True, text=True, timeout=timeout
        )
    except FileNotFoundError as error:
        raise MinerError("Install Elan and make lake available on PATH.") from error
    except subprocess.TimeoutExpired as error:
        raise MinerError(f"lake {' '.join(arguments)} exceeded {timeout}s.") from error
    output = "\n".join(part.rstrip() for part in (result.stdout, result.stderr) if part)
    if result.returncode:
        raise MinerError(f"lake {' '.join(arguments)} failed ({result.returncode})\n{output}")
    return output


def render_declarations(plan, keys, terms, *, aliases=None):
    parts = []
    for key in keys:
        declaration = plan.declarations[key]
        term = terms.get(key, "by sorry")
        signature = declaration["signature"].strip()
        body = "\n".join("  " + line if line else "" for line in term.strip().splitlines())
        name = declaration["name"]
        parts.append(f"theorem {(aliases or {}).get(name, name)} {signature} := (\n{body}\n)")
    return "\n\n".join(parts) + "\n"


def audit(plan, keys):
    return audit_names(plan, [plan.declarations[key]["name"] for key in keys])


def audit_names(plan, names):
    if not names:
        return ""
    permitted = json.dumps(plan.lean.get("permitted_axioms", []))
    targets = json.dumps(names)
    return f"""
open Lean Elab Command in
run_cmd do
  let permitted : List String := {permitted}
  let targets : List String := {targets}
  for name in targets do
    let target := (name.splitOn ".").foldl Name.str Name.anonymous
    unless (← getEnv).contains target do
      throwError ("Missing declaration " ++ name)
    for usedAxiom in ← Lean.collectAxioms target do
      unless permitted.contains usedAxiom.toString do
        throwError (name ++ " depends on an unpermitted axiom: " ++ usedAxiom.toString)
"""


def check_lean_source(root, code):
    with NamedTemporaryFile("w", suffix=".lean", dir=root, encoding="utf-8") as file:
        file.write(code)
        file.flush()
        return run_lake(root, "env", "lean", "-DwarningAsError=true", Path(file.name).name)


def check_target_spec(root, plan):
    code = """import TargetSpec
import Lean

open Lean Elab Command in
run_cmd do
  let imported := (← getEnv).allImportedModuleNames
  for name in [`Challenge, `Solution] do
    if imported.contains name then
      throwError m!"TargetSpec must be independent of {name}"
"""
    return check_lean_source(root, code + audit_names(
        plan, [contract["spec"] for contract in plan.target_contracts.values()]
    ))


def check_target_contract(root, plan, module):
    pairs = ", ".join(
        f"({json.dumps(plan.declarations[key]['name'])}, {json.dumps(contract['spec'])})"
        for key, contract in plan.target_contracts.items()
    )
    code = f"""import {module}
import TargetSpec
import Lean

open Lean Elab Command in
run_cmd liftTermElabM do
  let pairs : List (String × String) := [{pairs}]
  let toName := fun (s : String) => (s.splitOn ".").foldl Name.str Name.anonymous
  for (decl, spec) in pairs do
    let actual ← getConstInfo (toName decl)
    let .defnInfo expected ← getConstInfo (toName spec)
      | throwError (spec ++ " must be a definition of type Prop")
    unless expected.type == mkSort .zero do
      throwError (spec ++ " must be a definition of type Prop")
    let levels := actual.levelParams.map Level.param
    unless expected.levelParams.length == levels.length do
      throwError ("Target universe parameter count differs: " ++ decl ++ " vs " ++ spec)
    unless ← Meta.withTransparency .all (Meta.isDefEq actual.type (mkConst expected.name levels)) do
      throwError m!"Target contract mismatch for {{decl}} vs {{spec}}.\nActual: {{actual.type}}\nExpected: {{expected.value}}"
"""
    return check_lean_source(root, code)


def write_module(path, content):
    with NamedTemporaryFile("w", encoding="utf-8", dir=path.parent, delete=False) as file:
        temp = Path(file.name)
        file.write(content)
    try:
        os.replace(temp, path)
    finally:
        temp.unlink(missing_ok=True)


def seed_dependencies(root, plan, source):
    manifest = load_json(source / "lake-manifest.json")
    source_packages = source / ".lake" / "packages"
    packages = manifest["packages"]
    mathlib = next((package for package in packages if package["name"] == "mathlib"), None)
    if mathlib is None or plan.lean["mathlib"] not in {mathlib["rev"], mathlib.get("inputRev")}:
        raise MinerError("The dependency cache must use the Mathlib revision pinned by the case.")
    if (source / "lean-toolchain").read_text(encoding="utf-8").strip() != plan.lean["toolchain"]:
        raise MinerError("The dependency cache must use the Lean version pinned by the case.")
    revision = subprocess.run(
        ["git", "-C", str(source_packages / "mathlib"), "rev-parse", "HEAD"],
        capture_output=True, text=True,
    )
    if revision.returncode or revision.stdout.strip() != mathlib["rev"]:
        raise MinerError("The cached Mathlib checkout does not match its manifest.")
    destination = root / ".lake" / "packages"
    destination.parent.mkdir()
    if sys.platform == "darwin":
        copied = subprocess.run(["cp", "-cR", str(source_packages), str(destination)], capture_output=True)
        if copied.returncode:
            if destination.exists():
                shutil.rmtree(destination)
            shutil.copytree(source_packages, destination, symlinks=True)
    else:
        shutil.copytree(source_packages, destination, symlinks=True)
    mathlib["inputRev"] = plan.lean["mathlib"]
    mathlib["inherited"] = False
    mathlib["url"] = MATHLIB_URL
    manifest["name"] = "math_miner_run"
    save_json(root / "lake-manifest.json", manifest)


def render_submission(plan, terms=None):
    """Both Challenge and Solution use the same signatures and declaration order."""
    context = plan.lean.get("context", "")
    authored = [key for key in plan.declaration_order if key not in plan.reused]
    return f"import Reuse\n\n{context}\n\n" + render_declarations(plan, authored, terms or {})


def make_project(root, plan, reuse_dependencies=None, *, seed_run=None):
    from . import seed
    root.mkdir()
    (root / "lean-toolchain").write_text(plan.lean["toolchain"] + "\n", encoding="utf-8")
    config = 'name = "math_miner_run"\ndefaultTargets = ["Solution"]\n'
    if "mathlib" in plan.lean:
        config += (
            '\n[[require]]\nname = "mathlib"\n'
            f'git = "{MATHLIB_URL}"\n'
            f'rev = "{plan.lean["mathlib"]}"\n'
        )
    modules = ["Foundation", "Reuse", "Challenge", "Solution"]
    if plan.target_spec:
        modules.append("TargetSpec")
        shutil.copyfile(plan.root / plan.target_spec, root / "TargetSpec.lean")
    for module in modules:
        config += f'\n[[lean_lib]]\nname = "{module}"\n'
    if plan.modules:
        config += '\n[[lean_lib]]\nname = "MinerSupport"\n'
        config += "roots = " + json.dumps(list(plan.modules)) + "\n"
        for file in plan.modules.values():
            (root / file).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(plan.root / file, root / file)
    if plan.module_license:
        shutil.copyfile(plan.root / plan.module_license, root / "LICENSE.upstream")
    (root / "lakefile.toml").write_text(config, encoding="utf-8")
    foundation = (plan.root / plan.foundation).read_text(encoding="utf-8")
    (root / "Foundation.lean").write_text(foundation, encoding="utf-8")
    context = plan.lean.get("context", "")
    (root / "Reuse.lean").write_text(
        f"import Foundation\nimport Lean\n\n{context}\n\n"
        + render_declarations(plan, plan.reused, plan.reused)
        + audit(plan, plan.reused),
        encoding="utf-8",
    )
    (root / "Challenge.lean").write_text(render_submission(plan), encoding="utf-8")
    target_names = [plan.declarations[key]["name"] for key in plan.target_declarations]
    save_json(root / "comparator.json", {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": target_names,
        "permitted_axioms": plan.lean.get("permitted_axioms", []),
    })
    if plan.statement_check:
        shutil.copyfile(plan.root / plan.statement_check, root / "StatementCheck.lean")
    if reuse_dependencies is not None and "mathlib" not in plan.lean:
        raise MinerError("Reusing dependencies requires a Mathlib pin in the case.")
    if "mathlib" in plan.lean:
        if reuse_dependencies is not None:
            seed_dependencies(root, plan, reuse_dependencies.resolve())
        else:
            run_lake(root, "--keep-toolchain", "update", timeout=900)
        mathlib_toolchain = (root / ".lake/packages/mathlib/lean-toolchain").read_text(encoding="utf-8").strip()
        if mathlib_toolchain != plan.lean["toolchain"]:
            raise MinerError(
                f"Mathlib requires {mathlib_toolchain}; case pins {plan.lean['toolchain']}."
            )
    restored, report = {}, {"copied": [], "skipped": {}, "bytes": 0}
    if seed_run is not None:
        restored, report = seed.restore(root, plan, seed_run)
    diagnostics = run_lake(root, "build", "Challenge", timeout=900)
    if plan.target_spec:
        diagnostics += "\n" + run_lake(root, "build", "TargetSpec", timeout=900)
        diagnostics += "\n" + check_target_spec(root, plan)
        diagnostics += "\n" + check_target_contract(root, plan, "Challenge")
    index = seed.make_index(root, plan, restored)
    report["unchanged_artifacts"] = sorted(
        name for name, record in restored.items() if index["modules"].get(name) == record
    )
    save_json(root.parent / "build-seed.json", index)
    save_json(root.parent / "build-reuse.json", report)
    return diagnostics


def check_block(root, plan, keys, terms):
    context = plan.lean.get("context", "")
    source = f"import Reuse\nimport Lean\n\n{context}\n\n"
    source += render_declarations(plan, (key for key in terms if key not in plan.reused), terms)
    source += audit(plan, keys)
    with NamedTemporaryFile("w", suffix=".lean", dir=root, encoding="utf-8", delete=False) as file:
        path = Path(file.name)
        file.write(source)
    try:
        return run_lake(root, "env", "lean", str(path.name))
    finally:
        path.unlink(missing_ok=True)


def check_release(root, plan, terms, comparator):
    if comparator and "lake comparator" not in run_lake(root, "help", "comparator"):
        raise MinerError(
            f"{plan.lean['toolchain']} does not provide Lake Comparator. "
            "Prepare the case with a Comparator-capable toolchain."
        )
    write_module(root / "Solution.lean", render_submission(plan, terms))
    write_module(
        root / "Audit.lean",
        "import Solution\nimport Lean\n" + audit(plan, plan.declaration_order),
    )
    local_output = run_lake(root, "build", "Solution") + "\n" + run_lake(root, "env", "lean", "Audit.lean")
    if plan.target_spec:
        local_output += "\n" + check_target_contract(root, plan, "Solution")
    if plan.statement_check:
        local_output += "\n" + run_lake(root, "env", "lean", "-DwarningAsError=true", "StatementCheck.lean")
    if comparator:
        compare_output = run_lake(root, "comparator", "--config", "comparator.json", timeout=900)
        return "comparator", local_output + "\n" + compare_output
    return "lean-kernel-and-axiom-audit", local_output
