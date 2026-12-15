"""Persist the reviewed plan, task leases, and verification results for one run."""

from __future__ import annotations

import fcntl
import hashlib
import json
import shutil
import sqlite3
import time
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory
from uuid import uuid4

from . import lean
from .plan import MinerError, Plan, load_json, prerequisite_closure, save_json


def checksum(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


class Workspace:
    def __init__(self, root: Path):
        self.root = root.resolve()
        self.project = self.root / "lean"
        self.database_path = self.root / "tasks.sqlite3"
        if not self.database_path.is_file():
            raise MinerError(f"No prepared Math Miner run at {self.root}")
        for relative, expected in load_json(self.root / "snapshot.json").items():
            file = self.root / relative
            if not file.is_file() or checksum(file) != expected:
                raise MinerError(f"Prepared input changed: {relative}. Prepare a new run for a revised plan.")
        self.plan = Plan(self.root / "input", frozen=True)

    @classmethod
    def prepare(cls, case, root, reuse_dependencies=None, *, reuse_build=None):
        seed = cls(reuse_build) if reuse_build is not None else None
        return cls.prepare_plan(Plan(case), root, reuse_dependencies, seed_run=seed)

    @classmethod
    def prepare_plan(cls, plan, root, reuse_dependencies=None, *, revision=None, seed_run=None):
        if seed_run is not None:
            if reuse_dependencies is not None:
                raise MinerError("Choose either --reuse-build or --reuse-dependencies.")
            if "mathlib" in plan.lean:
                reuse_dependencies = seed_run.project
        root = root.resolve()
        if root.exists():
            raise MinerError(f"Run directory already exists: {root}")
        if plan.missing_modules:
            raise MinerError(f"{len(plan.missing_modules)} locked modules missing. "
                             f"Run python3 -m math_miner fetch {plan.root} before prepare.")
        root.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(prefix=".math-miner-prepare-", dir=root.parent) as temporary:
            pending = Path(temporary) / "run"
            snapshots = []
            for relative in plan.input_files():
                destination = pending / "input" / relative
                destination.parent.mkdir(parents=True, exist_ok=True)
                if revision is not None and relative == Path("case.json"):
                    save_json(destination, plan.case)
                elif relative in plan.generated_modules:
                    destination.write_bytes(plan.generated_modules[relative])
                else:
                    shutil.copyfile(plan.module_inputs.get(relative, plan.root / relative), destination)
                snapshots.append(destination)

            frozen = Plan(pending / "input", frozen=True)
            if revision is not None:
                record = "discovery.json" if "add_requires" in revision else "split.json"
                save_json(pending / record, revision)
                snapshots.append(pending / record)
            if frozen.missing_modules:
                raise MinerError("Locked modules missing from frozen input.")
            save_json(pending / "blueprint.json", {
                key: frozen.case[key] for key in ("version", "title", "sources", "nodes", "targets")
            })
            save_json(pending / "plan.json", frozen.summary())
            for key in frozen.block_order:
                write_packet(pending, frozen, key)
            diagnostics = lean.make_project(pending / "lean", frozen, reuse_dependencies, seed_run=seed_run)
            snapshots.extend([pending / "build-seed.json", pending / "build-reuse.json"])
            (pending / "prepare.log").write_text(diagnostics + "\n", encoding="utf-8")
            snapshots.extend(file for file in (pending / "lean").iterdir() if file.is_file())
            snapshots.extend(pending / "lean" / file for file in frozen.modules.values())
            save_json(pending / "snapshot.json", {
                str(file.relative_to(pending)): checksum(file) for file in snapshots
            })
            with sqlite3.connect(pending / "tasks.sqlite3") as db:
                db.execute("""
                    CREATE TABLE task (
                        id TEXT PRIMARY KEY,
                        worker TEXT,
                        token TEXT,
                        claimed_at REAL,
                        elapsed_seconds REAL,
                        proof TEXT,
                        diagnostics TEXT NOT NULL DEFAULT ''
                    )
                """)
                db.executemany("INSERT INTO task (id) VALUES (?)", [(key,) for key in frozen.block_order])
            db.close()
            if revision is not None:
                cls.check_base(revision)
            pending.rename(root)
        return cls(root)

    @classmethod
    def check_base(cls, revision):
        base = cls(Path(revision["base_run"]))
        if checksum(base.root / "snapshot.json") != revision["base_sha256"]:
            raise MinerError("Base snapshot changed during preflight. Run the preflight again.")

    @contextmanager
    def database(self, write=False):
        db = sqlite3.connect(self.database_path, timeout=10)
        db.row_factory = sqlite3.Row
        try:
            with db:
                if write:
                    db.execute("BEGIN IMMEDIATE")
                db.execute("""
                    CREATE TABLE IF NOT EXISTS attempt (
                        id INTEGER PRIMARY KEY,
                        block TEXT NOT NULL,
                        worker TEXT NOT NULL,
                        phase TEXT NOT NULL,
                        outcome TEXT NOT NULL,
                        claimed_at REAL NOT NULL,
                        started_at REAL NOT NULL,
                        finished_at REAL NOT NULL,
                        check_seconds REAL,
                        diagnostics TEXT NOT NULL
                    )
                """)
                yield db
        finally:
            db.close()

    def states(self, db):
        rows = {row["id"]: row for row in db.execute("SELECT * FROM task")}
        statuses = {}
        for key in self.plan.block_order:
            row = rows[key]
            waiting = [parent for parent in self.plan.block_graph[key] if rows[parent]["proof"] is None]
            state = "ready"
            if row["proof"] is not None:
                state = "verified"
            elif row["token"] is not None:
                state = "claimed"
            elif waiting or self.plan.block_gaps[key]:
                state = "blocked"
            statuses[key] = {
                "state": state,
                "worker": row["worker"],
                "waiting_for": waiting,
                "gaps": self.plan.block_gaps[key],
                "elapsed_seconds": row["elapsed_seconds"],
                "diagnostics": row["diagnostics"],
                "attempts": 0,
                "lean_check_seconds": 0,
            }
        return statuses

    def status(self):
        with self.database() as db:
            states = self.states(db)
            if self.has_attempts(db):
                for row in db.execute("""
                    SELECT block, COUNT(*) AS count, SUM(check_seconds) AS lean_seconds
                    FROM attempt WHERE phase != 'release' GROUP BY block
                """):
                    states[row["block"]]["attempts"] = row["count"]
                    states[row["block"]]["lean_check_seconds"] = row["lean_seconds"] or 0
        return {
            "run": str(self.root),
            "title": self.plan.case["title"],
            "open_gaps": self.plan.open_gaps,
            "target_contract": "checked" if self.plan.target_spec else "not_configured",
            "blocks": states,
        }

    def history(self, key=None):
        if key is not None and key not in self.plan.blocks:
            raise MinerError(f"Unknown block: {key}")
        with self.database() as db:
            if not self.has_attempts(db):
                return []
            attempts = db.execute(
                "SELECT * FROM attempt WHERE (? IS NULL OR block = ?) ORDER BY id", (key, key)
            )
            entries = []
            for row in attempts:
                declarations = self.plan.blocks[row["block"]]["declarations"]
                entries.append({
                    **dict(row),
                    "declarations": declarations,
                    "paper_nodes": list(dict.fromkeys(self.plan.declarations[x]["node"] for x in declarations)),
                })
            return entries

    @staticmethod
    def has_attempts(db):
        return db.execute("SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = 'attempt'").fetchone()

    def claim(self, worker, block=None, *, exclude=(), order=None):
        if not worker.strip():
            raise MinerError("Worker name must not be empty.")
        with self.database(write=True) as db:
            active = db.execute(
                "SELECT id, token FROM task WHERE worker = ? AND token IS NOT NULL", (worker,)
            ).fetchone()
            if active is not None:
                key, token = active["id"], active["token"]
                if key in exclude or (block is not None and key != block):
                    return None
            else:
                states = self.states(db)
                key = next(
                    (name for name in (self.plan.block_order if order is None else order)
                     if name not in exclude and states[name]["state"] == "ready"
                     and (block is None or name == block)),
                    None,
                )
                if key is None:
                    return None
                token = uuid4().hex
                db.execute(
                    "UPDATE task SET worker = ?, token = ?, claimed_at = ? WHERE id = ?",
                    (worker, token, time.time(), key),
                )
        return {"block": key, "token": token, "packet": str(self.root / "tasks" / key / "README.md")}

    def drop_automatic_claim(self, key, token):
        """A failed attempt already has a history entry. Leave its diagnostic intact."""
        with self.database(write=True) as db:
            db.execute(
                """UPDATE task SET token = NULL, worker = NULL, claimed_at = NULL
                   WHERE id = ? AND token = ? AND proof IS NULL""", (key, token),
            )

    def check_token(self, db, key, token):
        row = db.execute("SELECT token, worker, claimed_at FROM task WHERE id = ?", (key,)).fetchone()
        if row is None or row["token"] is None or row["token"] != token:
            raise MinerError(f"No active claim for block {key} with this token.")
        return row

    @staticmethod
    def record_attempt(db, key, claim, phase, outcome, started, diagnostics, check_seconds=None):
        db.execute("""
            INSERT INTO attempt (block, worker, phase, outcome, claimed_at, started_at,
                                 finished_at, check_seconds, diagnostics)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
        """, (key, claim["worker"], phase, outcome, claim["claimed_at"], started,
              time.time(), check_seconds, diagnostics))

    def release(self, key, token, note, *, input_error=False):
        with self.database(write=True) as db:
            claim = self.check_token(db, key, token)
            self.record_attempt(db, key, claim, "input" if input_error else "release",
                                "failed" if input_error else "released", time.time(), note)
            db.execute(
                "UPDATE task SET token = NULL, worker = NULL, claimed_at = NULL, diagnostics = ? WHERE id = ?",
                (note, key),
            )

    def reject_input(self, key, token, error):
        with self.database(write=True) as db:
            claim = self.check_token(db, key, token)
            self.record_attempt(db, key, claim, "input", "failed", time.time(), error)
            db.execute("UPDATE task SET diagnostics = ? WHERE id = ?", (error, key))

    def submit_file(self, key, token, path, *, release_on_read_error=False):
        try:
            terms = load_json(path)
        except (OSError, ValueError) as error:
            message = f"Cannot read proof for {key}: {error}"
            if release_on_read_error:
                self.release(key, token, message, input_error=True)
            else:
                self.reject_input(key, token, message)
            raise MinerError(message) from error
        return self.submit(key, token, terms)

    def submit(self, key, token, submitted):
        with self.database() as db:
            self.check_token(db, key, token)
            # Rechecking a whole upstream block also needs the prerequisites of its sibling declarations.
            upstream_blocks = prerequisite_closure(self.plan.block_graph, self.plan.block_graph[key])
            upstream_terms = self.verified_terms(db, upstream_blocks)
        keys = self.plan.blocks[key]["declarations"]
        error = None
        if not isinstance(submitted, dict) or set(submitted) != set(keys):
            error = f"Expected proof terms for exactly these declarations: {', '.join(keys)}"
        elif any(not isinstance(term, str) or not term.strip() for term in submitted.values()):
            error = "Each submitted proof must be a non-empty Lean term."
        if error:
            self.reject_input(key, token, error)
            raise MinerError(error)
        proof_terms = {**upstream_terms, **submitted}
        ordered_terms = {
            name: proof_terms[name] for name in self.plan.declaration_order if name in proof_terms
        }
        started = time.time()
        check_start = time.perf_counter()
        try:
            diagnostics = lean.check_block(self.project, self.plan, keys, ordered_terms)
        except MinerError as error:
            duration = time.perf_counter() - check_start
            with self.database(write=True) as db:
                claim = self.check_token(db, key, token)
                self.record_attempt(db, key, claim, "lean", "failed", started, str(error), duration)
                db.execute("UPDATE task SET diagnostics = ? WHERE id = ?", (str(error), key))
            raise
        duration = time.perf_counter() - check_start
        with self.database(write=True) as db:
            claim = self.check_token(db, key, token)
            self.record_attempt(db, key, claim, "lean", "passed", started, diagnostics, duration)
            db.execute(
                """UPDATE task
                   SET proof = ?, token = NULL, diagnostics = ?, elapsed_seconds = ? - claimed_at
                   WHERE id = ?""",
                (json.dumps(submitted, ensure_ascii=False), diagnostics, time.time(), key),
            )
        return {"block": key, "state": "verified", "diagnostics": diagnostics}

    def verified_terms(self, db, blocks):
        terms = {}
        for key in blocks:
            row = db.execute("SELECT proof FROM task WHERE id = ?", (key,)).fetchone()
            if row["proof"] is None:
                raise MinerError(f"Block {key} has no verified proof.")
            terms.update(json.loads(row["proof"]))
        return terms

    @contextmanager
    def verification_lock(self):
        """Exclude a concurrent release check or export for this same run."""
        with (self.root / "verify.lock").open("a") as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError as error:
                raise MinerError("Another verification is already running.") from error
            yield

    def verify(self, comparator=False):
        if self.plan.open_gaps:
            raise MinerError(f"Open mathematical gaps: {', '.join(self.plan.open_gaps)}")
        with self.database() as db:
            states = self.states(db)
            pending = [key for key, state in states.items() if state["state"] != "verified"]
            if pending:
                raise MinerError(f"Blocks still unverified: {', '.join(pending)}")
            terms = self.verified_terms(db, self.plan.block_order)
        with self.verification_lock():
            mode, diagnostics = lean.check_release(self.project, self.plan, terms, comparator)
            (self.root / "verify.log").write_text(diagnostics.strip() + "\n", encoding="utf-8")
            receipt = {
                "status": "verified",
                "method": mode,
                "toolchain": self.plan.lean["toolchain"],
                "targets": load_json(self.project / "comparator.json")["theorem_names"],
                "solution_sha256": checksum(self.project / "Solution.lean"),
                "challenge_sha256": checksum(self.project / "Challenge.lean"),
                "checks": {
                    "proof_and_axioms": "passed",
                    "target_contract": "passed" if self.plan.target_spec else "not_configured",
                    "statement_check": "passed" if self.plan.statement_check else "not_configured",
                    "comparator": "passed" if comparator else "not_run",
                },
            }
            if self.plan.target_spec:
                receipt["target_spec_sha256"] = checksum(self.project / "TargetSpec.lean")
                receipt["target_contracts"] = self.plan.target_contracts
            if self.plan.statement_check:
                receipt["statement_check_sha256"] = checksum(self.project / "StatementCheck.lean")
            if "mathlib" in self.plan.lean:
                receipt["mathlib"] = self.plan.lean["mathlib"]
            if self.plan.module_lock:
                receipt["module_lock_sha256"] = checksum(self.plan.root / self.plan.module_lock)
            save_json(self.root / f"verification-{mode}.json", receipt)
            return receipt


def write_packet(root, plan, key):
    directory = root / "tasks" / key
    directory.mkdir(parents=True)
    block = plan.blocks[key]
    declarations = set(block["declarations"])
    closure = prerequisite_closure(plan.declaration_graph, declarations)
    upstream = closure - declarations
    inherited = {parent for name in upstream for parent in plan.declaration_graph[name]}
    nearest = upstream - inherited
    notes = [
        f"# {key}",
        "",
        f"预计行数：{block.get('estimated_lines', '待评估')}",
        f"上游任务：{', '.join(plan.block_graph[key]) or '无'}",
        f"数学缺口：{', '.join(plan.block_gaps[key]) or '无'}",
        "",
        "提交 [proof.template.json](proof.template.json) 所列的证明项，保留下面的目标签名。",
        "共用 Lean 环境见 [基础定义](../../lean/Foundation.lean) 和 [已复用声明](../../lean/Reuse.lean)。",
        "完整的上游声明、原文定位与推导见 [依赖详情](context.md)。",
        "",
        "## 最近的上游声明",
        "",
    ]
    notes += [
        f"- {plan.declarations[name]['name']} {plan.declarations[name]['signature']}"
        for name in plan.declaration_order if name in nearest
    ] or ["当前块无上游 Lean 声明。"]
    local_nodes = set()
    used_nodes = set()
    for name in plan.declaration_order:
        if name not in declarations:
            continue
        declaration = plan.declarations[name]
        node_key = declaration["node"]
        notes += ["", f"## {name}", "", "~~~lean",
                  f"theorem {declaration['name']} {declaration['signature']}", "~~~"]
        for reference in declaration.get("references", []):
            notes.append(f"- 复用线索：{reference}")
        local_nodes.add(node_key)
        used_nodes.update(plan.declaration_nodes[name])
    notes += ["", "## 论文与局部证明", *paper_notes(plan, local_nodes)]
    (directory / "README.md").write_text("\n".join(notes) + "\n", encoding="utf-8")
    context = ["# 依赖详情", "", "## 完整的上游声明", ""]
    context += [
        f"- {plan.declarations[name]['name']} {plan.declarations[name]['signature']}"
        for name in plan.declaration_order if name in upstream
    ] or ["当前块无上游 Lean 声明。"]
    context += ["", "## 下游声明", ""]
    context += [
        f"- {plan.declarations[name]['name']}"
        for name in plan.declaration_order
        if declarations.intersection(plan.declaration_graph[name]) and name not in declarations
    ] or ["当前块无下游 Lean 声明。"]
    context += ["", "## 论文节点", *paper_notes(plan, used_nodes)]
    (directory / "context.md").write_text("\n".join(context) + "\n", encoding="utf-8")
    save_json(directory / "proof.template.json", {name: "" for name in block["declarations"]})


def paper_notes(plan, keys):
    notes = []
    for node_key in plan.paper_order:
        if node_key not in keys:
            continue
        node = plan.nodes[node_key]
        source = node["source"]
        first, last = source["lines"]
        citation = plan.sources[source["id"]]
        label = citation["path"]
        notes += ["", f"### {node_key}", "", f"{label}，{first}–{last} 行", "",
                  node["statement"], "", node["argument"], ""]
        if locator := citation.get("locator"):
            notes.append(locator)
        if url := citation.get("url"):
            notes.append(f"[原文]({url})")
        notes += [f"- 待办：{gap}" for gap in node.get("gaps", [])]
        notes += [f"> {line}" for line in plan.excerpt(node_key).splitlines()]
    return notes
