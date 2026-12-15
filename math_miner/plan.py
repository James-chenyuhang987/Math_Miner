"""Load a reviewed paper blueprint and derive its Lean task graph."""

from __future__ import annotations

import json
import re
from graphlib import CycleError, TopologicalSorter
from pathlib import Path


class MinerError(Exception):
    """A project error that should be shown directly to the operator."""


def load_json(path):
    with path.open(encoding="utf-8") as file:
        return json.load(file)


def save_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def identifier(value, label, pattern=r"[a-z][a-z0-9_-]*"):
    if not isinstance(value, str) or not re.fullmatch(pattern, value):
        raise MinerError(f"Invalid {label}: {value!r}")
    return value


def by_id(records, label):
    result = {}
    for record in records:
        key = identifier(record["id"], f"{label} ID")
        if key in result:
            raise MinerError(f"Duplicate {label}: {key}")
        result[key] = record
    return result


def local_file(root, relative):
    path = Path(relative)
    if path.is_absolute() or ".." in path.parts or not (root / path).resolve().is_relative_to(root):
        raise MinerError(f"Input path must stay inside the case directory: {relative}")
    if not (root / path).is_file():
        raise MinerError(f"Input file does not exist: {relative}")
    return path


def dependency_order(graph, label):
    for key, dependencies in graph.items():
        for dependency in dependencies:
            if dependency not in graph:
                raise MinerError(f"{label} {key} has unknown prerequisite {dependency}")
    try:
        return tuple(TopologicalSorter(graph).static_order())
    except CycleError as error:
        cycle = " -> ".join(error.args[1])
        raise MinerError(f"Cycle in {label} dependencies: {cycle}") from error


def prerequisite_closure(graph, roots):
    visited = set()
    pending = list(roots)
    while pending:
        key = pending.pop()
        if key not in visited:
            visited.add(key)
            pending.extend(graph[key])
    return visited


LEAN_NAME = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"


class PaperPlan:
    def __init__(self, root: Path, case=None):
        self.root = root.resolve()
        self.case = case if case is not None else load_json(self.root / "case.json")
        if self.case["version"] != 1:
            raise MinerError("Only case format version 1 is supported.")
        self.sources = by_id(self.case["sources"], "source")
        self.source_text = {
            key: (self.root / local_file(self.root, source["path"])).read_text(encoding="utf-8").splitlines()
            for key, source in self.sources.items()
        }
        self.nodes = by_id(self.case["nodes"], "paper node")
        self.read_paper()

    def read_paper(self):
        self.paper_graph = {}
        for key, node in self.nodes.items():
            if node["kind"] not in {"definition", "lemma", "theorem", "reference"}:
                raise MinerError(f"Unknown paper node kind for {key}: {node['kind']}")
            if not node["statement"].strip():
                raise MinerError(f"Missing mathematical statement for {key}")
            if not node.get("gaps") and not node["argument"].strip():
                raise MinerError(f"Missing mathematical argument for {key}")
            self.excerpt(key)
            self.paper_graph[key] = list(dict.fromkeys(
                node.get("statement_dependencies", []) + node.get("proof_dependencies", [])
            ))
        self.paper_order = dependency_order(self.paper_graph, "paper node")
        self.targets = self.case["targets"]
        if not self.targets or any(
            key not in self.nodes or self.nodes[key]["kind"] != "theorem" for key in self.targets
        ):
            raise MinerError("Each target must reference a theorem node in the paper blueprint.")
        self.relevant_nodes = prerequisite_closure(self.paper_graph, self.targets)
        self.open_gaps = sorted(key for key in self.relevant_nodes if self.nodes[key].get("gaps"))

    def excerpt(self, key):
        source = self.nodes[key]["source"]
        if source["id"] not in self.sources:
            raise MinerError(f"Unknown source {source['id']} for {key}")
        lines = self.source_text[source["id"]]
        first, last = source["lines"]
        if type(first) is not int or type(last) is not int or not 1 <= first <= last <= len(lines):
            raise MinerError(f"Invalid source lines for {key}: {first}–{last}")
        return "\n".join(lines[first - 1:last])

    def summary(self):
        return {
            "title": self.case["title"],
            "targets": self.targets,
            "paper_order": [name for name in self.paper_order if name in self.relevant_nodes],
            "open_gaps": {key: self.nodes[key]["gaps"] for key in self.open_gaps},
        }

    def proof_graph(self):
        keys = [key for key in self.paper_order if key in self.relevant_nodes]
        names = {key: f"N{index}" for index, key in enumerate(keys)}
        lines = ["# 证明依赖图", "", self.case["title"], "",
                 "箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。",
                 "", "```mermaid", "flowchart TD"]
        for key in keys:
            style = ":::target" if key in self.targets else ""
            label = f"{key} · {self.nodes[key]['kind']}"
            lines.append(f"    {names[key]}[\"{label}\"]{style}")
        for key in keys:
            for parent in self.nodes[key].get("statement_dependencies", []):
                lines.append(f"    {names[parent]} -.-> {names[key]}")
            for parent in self.nodes[key].get("proof_dependencies", []):
                lines.append(f"    {names[parent]} --> {names[key]}")
        lines.extend(["    classDef target stroke-width:3px", "```"])
        return "\n".join(lines) + "\n"


class Plan(PaperPlan):
    def input_files(self):
        """All files that define the task before any candidate proof is submitted."""
        paths = {Path("case.json"), self.foundation, *self.modules.values()}
        paths.update(Path(source["path"]) for source in self.sources.values())
        paths.update(path for path in (
            self.statement_check, self.target_spec, self.module_license, self.module_lock
        ) if path)
        return sorted(paths)

    def __init__(self, root: Path, case=None, *, frozen=False, _imports=None):
        super().__init__(root, case)
        if "lean" not in self.case:
            raise MinerError("Add the Lean declarations and task blocks before preparing this blueprint.")
        self.lean = self.case["lean"]
        self.foundation = local_file(self.root, self.lean["foundation"])
        self.modules = {}
        self.module_inputs = {}
        self.generated_modules = {}
        reserved = {"foundation", "challenge", "reuse", "statementcheck", "solution", "targetspec",
                    "audit", "showaxioms"}
        def register(name):
            identifier(name, "Lean module name", LEAN_NAME)
            if name.casefold() in reserved:
                raise MinerError(f"Conflicting Lean module: {name}")
            reserved.add(name.casefold())

        shared = self.lean.get("shared_modules", {})
        for name in self.lean.get("modules", []):
            register(name)
            relative = Path(*name.split(".")).with_suffix(".lean")
            origin = self.root
            if name in shared:
                sibling = identifier(shared[name], "shared case directory")
                # Prepared runs already contain a frozen copy under the local module name.
                if not frozen:
                    if (origin / relative).exists():
                        raise MinerError(f"Local file shadows a shared module: {name}")
                    origin = self.root.parent / sibling
                    if origin.resolve() != origin or not (origin / "case.json").is_file():
                        raise MinerError(f"Shared module must come from a sibling case: {sibling}")
            self.modules[name] = local_file(origin, relative)
            self.module_inputs[relative] = origin / relative
        if shared.keys() - self.modules.keys():
            raise MinerError("Every shared module must be listed in lean.modules.")
        self.verified_modules = self.lean.get("verified_modules", {})
        if not isinstance(self.verified_modules, dict):
            raise MinerError("lean.verified_modules must map module names to import specifications.")
        # One cache for the recursive load only. A later Plan must reread all upstream files.
        if _imports is None:
            _imports = {}
        for name, spec in self.verified_modules.items():
            from .archive import resolve_import, validate_import
            from .sources import sha
            register(name)
            validate_import(spec)
            relative = Path(*name.split(".")).with_suffix(".lean")
            if frozen:
                self.module_inputs[relative] = self.root / local_file(self.root, relative)
                if sha(self.module_inputs[relative].read_bytes()) != spec["sha256"]:
                    raise MinerError(f"Verified import digest mismatch: {name}")
            else:
                if (self.root / relative).exists():
                    raise MinerError(f"Local file shadows a verified import: {name}")
                self.generated_modules[relative] = resolve_import(self.root, spec, self.lean, _imports)
            self.modules[name] = relative
        self.module_lock = None
        self.missing_modules = []
        if "module_lock" in self.lean:
            from .sources import cache_file, module_path, read_lock, sha
            self.module_lock = local_file(self.root, self.lean["module_lock"])
            self.lock = read_lock(self.root, self.module_lock)
            for entry in self.lock["modules"]:
                name = entry["name"]
                register(name)
                relative = module_path(entry)
                if (self.root / relative).is_file():
                    path = self.root / local_file(self.root, relative)
                elif frozen:
                    raise MinerError(f"Missing frozen module: {name}")
                else:
                    path = cache_file(self.root, entry)
                if not path.is_file():
                    self.missing_modules.append(name)
                elif sha(path.read_bytes()) != entry["sha256"]:
                    raise MinerError(f"Locked module SHA-256 mismatch: {name}. Check the file or run fetch.")
                self.modules[name] = relative
                self.module_inputs[relative] = path
        self.statement_check = (
            local_file(self.root, self.lean["statement_check"]) if "statement_check" in self.lean else None
        )
        self.module_license = (
            local_file(self.root, self.lean["module_license"]) if "module_license" in self.lean else None
        )
        self.declarations = by_id(self.lean["declarations"], "declaration")
        self.blocks = by_id(self.lean["blocks"], "block")
        self.read_lean_plan()
        self.target_spec = None
        self.target_contracts = {}
        if "target_contract" in self.lean:
            contract = self.lean["target_contract"]
            self.target_spec = local_file(self.root, contract["file"])
            self.target_contracts = contract["statements"]
            if self.target_contracts.keys() != set(self.target_declarations):
                raise MinerError("Target contract must cover exactly the target declaration IDs.")
            for statement in self.target_contracts.values():
                identifier(statement["spec"], "trusted proposition name", LEAN_NAME)
                if statement["scope"] not in {"exact", "specialization", "corollary"}:
                    raise MinerError("Target scope must be exact, specialization or corollary.")
                if statement["scope"] != "exact" and not statement.get("note", "").strip():
                    raise MinerError("A specialization or corollary must describe its scope.")

    @property
    def target_declarations(self):
        return dict.fromkeys(key for node in self.targets for key in self.node_declarations[node])

    def read_lean_plan(self):
        identifier(self.lean["toolchain"], "Lean toolchain", r"leanprover/lean4:v\d+\.\d+\.\d+(?:-rc\d+)?")
        if "mathlib" in self.lean:
            identifier(self.lean["mathlib"], "Mathlib pin", r"v\d+\.\d+\.\d+(?:-rc\d+)?|[a-f0-9]{40}")
        for name in self.lean.get("permitted_axioms", []):
            identifier(name, "permitted axiom", LEAN_NAME)
            if name == "sorryAx" or name.endswith(".sorryAx"):
                raise MinerError("A proof placeholder cannot be an allowed axiom.")

        self.node_declarations = {key: [] for key in self.nodes}
        names = set()
        for key, declaration in self.declarations.items():
            node = declaration["node"]
            if node not in self.relevant_nodes or self.nodes[node]["kind"] == "definition":
                raise MinerError(f"Declaration {key} must map to a relevant non-definition node: {node}")
            self.node_declarations[node].append(key)
            name = identifier(declaration["name"], "Lean declaration name", LEAN_NAME)
            if name in names:
                raise MinerError(f"Duplicate Lean declaration name: {name}")
            names.add(name)
            if not declaration["signature"].strip():
                raise MinerError(f"Missing Lean signature for {key}")
            coverage = declaration["coverage"]
            if coverage not in {"reuse", "bridge", "new"}:
                raise MinerError(f"Unknown coverage for {key}: {coverage}")
            if coverage == "reuse":
                identifier(declaration["reuse_from"], "reused declaration", LEAN_NAME)
                if not declaration["term"].strip():
                    raise MinerError(f"Missing reuse proof term for {key}")
        for node in self.relevant_nodes:
            if self.nodes[node]["kind"] != "definition" and not self.node_declarations[node]:
                raise MinerError(f"Missing Lean declaration for {node}")

        self.declaration_graph = {}
        self.declaration_nodes = {}
        for key, declaration in self.declarations.items():
            nodes = prerequisite_closure(self.paper_graph, [declaration["node"]])
            self.declaration_nodes[key] = nodes
            prerequisites = [
                name
                for node in self.paper_order
                if node in nodes and node != declaration["node"]
                for name in self.node_declarations[node]
            ]
            self.declaration_graph[key] = list(dict.fromkeys(declaration.get("requires", []) + prerequisites))
        self.declaration_order = dependency_order(self.declaration_graph, "Lean declaration")
        self.reused = {
            key: self.declarations[key]["term"]
            for key in self.declaration_order
            if self.declarations[key]["coverage"] == "reuse"
        }
        for key in self.reused:
            if any(parent not in self.reused for parent in self.declaration_graph[key]):
                raise MinerError(f"Reuse declaration {key} depends on an unfinished Lean declaration.")
        self.read_blocks()

    def read_blocks(self):
        self.owners = {}
        for key, block in self.blocks.items():
            size = block.get("estimated_lines")
            if not block["declarations"] or (size is not None and (type(size) is not int or size < 1)):
                raise MinerError(f"Block {key} needs declarations and a positive estimate if given.")
            for declaration in block["declarations"]:
                if declaration not in self.declarations or declaration in self.reused:
                    raise MinerError(f"Invalid declaration {declaration} in block {key}")
                if declaration in self.owners:
                    raise MinerError(f"Declaration {declaration} belongs to more than one block.")
                self.owners[declaration] = key
        missing = self.declarations.keys() - self.reused.keys() - self.owners.keys()
        if missing:
            raise MinerError(f"Declarations without a block: {', '.join(sorted(missing))}")

        self.block_graph = {}
        self.block_gaps = {}
        for key, block in self.blocks.items():
            ancestors = prerequisite_closure(self.declaration_graph, block["declarations"])
            prerequisites = {
                self.owners[name] for name in ancestors if name in self.owners and self.owners[name] != key
            }
            self.block_graph[key] = [name for name in self.blocks if name in prerequisites]
            self.block_gaps[key] = sorted({
                node for name in ancestors for node in self.declaration_nodes[name]
                if self.nodes[node].get("gaps")
            })
        self.block_order = dependency_order(self.block_graph, "block")

    def summary(self):
        return {
            **super().summary(),
            **({"locked_sources": {"repo": self.lock["repo"], "revision": self.lock["revision"],
                                   "modules": len(self.lock["modules"]), "missing": self.missing_modules,
                                   "overrides": [m["origin"] for m in self.lock["modules"] if "origin" in m]}}
               if self.module_lock else {}),
            **({"verified_modules": self.verified_modules} if self.verified_modules else {}),
            "target_contracts": self.target_contracts,
            "coverage": {
                key: {
                    "node": declaration["node"],
                    "name": declaration["name"],
                    "mode": declaration["coverage"],
                    "references": declaration.get("references", []),
                    **({"reuse_from": declaration["reuse_from"]} if key in self.reused else {}),
                }
                for key, declaration in self.declarations.items()
            },
            "blocks": {
                key: {**self.blocks[key], "depends_on": self.block_graph[key], "gaps": self.block_gaps[key]}
                for key in self.block_order
            },
        }

    def proof_graph(self):
        blocks = [
            f"- `{key}` ← {', '.join(self.block_graph[key]) or '无待完成的上游任务'}"
            for key in self.block_order
        ]
        return super().proof_graph() + "\n## Lean 任务\n\n" + "\n".join(blocks) + "\n"


def read_plan(root):
    case = load_json(root / "case.json")
    return Plan(root, case) if "lean" in case else PaperPlan(root, case)
