"""Export the checked theorem library and the independent replay fixture."""

from __future__ import annotations

import json
from pathlib import Path

from math_miner.archive import check_archive
from math_miner.plan import Plan, load_json
from math_miner.schedule import longest_chains


ROOT = Path(__file__).resolve().parents[1]
CASE = "erdos-732-sharp"
OUTPUT = ROOT / "docs" / "console" / "case.js"
LIBRARY = OUTPUT.with_name("library.js")

# Names correspond to positions in the hand-laid-out graph. Fail if that
# mapping changes, even if the number of blocks stays the same.
NAMES = {
    "moments": "关联计数", "multiplicity": "重数求和", "alphabet": "奇偶标号",
    "cost": "商的代价", "padding": "分拆补位", "radix": "余数计数",
    "primes": "素数渐近", "transfer": "平面构造", "absorb": "对数吸收",
    "squares": "平方和界", "overflow": "大块超额", "packet": "标号重数",
    "interval": "素数区间", "budget": "分拆总量", "plane": "选取平面阶",
    "code": "分拆编码", "lower": "参数下界", "bound": "显式上界",
    "below": "渐近下界", "round": "取整误差", "above": "渐近上界",
    "limit": "极限合成",
}

# Short reading notes from the case READMEs. The exported target statement and
# Lean signature below are kept verbatim, separate from these explanations.
FULL_LINES = "对 n 个平面点，把所有确定直线上的点数按非降序排列，保留重数。f(n) 是不同列表的数量。"
EXCEPTIONS = "至少含三个点的直线称为大直线。位于至少三条大直线上的点称为例外点。"
COMPONENTS = "将连通分量的顶点数按降序排列，保留并列、缺项补零。第 r 项记作 Lᵣ，除以 n^(2/3) 后得到归一化分量大小。"
DESIGN = "n 个点和 m 个块组成完整设计，每对不同点恰好同属一个块。击中集与每个块都有公共点。"
BLOCKS = "在 n 个点上，每个块至少含两个点，每对不同点恰好同属一个块。F(n) 是不同的非增块大小列表数。"
DIVISORS = "τ(n) 是 n 的正因子数，τ⁺(n) 计至少含一个正因子的区间 [2ᵏ, 2ᵏ⁺¹) 的个数。"
CONTEXT = {
    "cube-hitting": "均匀随机取有限集 U 的子集 X。若 X 与每个给定集合 Sᵢ 都有公共点，就称 X 击中整个集合族。",
    "erdos-448": DIVISORS,
    "erdos-448-asymptotic": DIVISORS + "记 R = τ⁺/τ，Aₓ 表示 τ⁺ < xτ 的事件，Bₓ 表示 R ≤ x 的事件。",
    "erdos-664": "从阶 q 的射影平面出发，n = q²+q+1。每个点与直线的关联独立保留，概率为 1/2。击中集须与每个保留的块相交。",
    "erdos-664-block-design": DESIGN,
    "erdos-664-loglog": DESIGN,
    "erdos-732": BLOCKS,
    CASE: BLOCKS + "s 为整数阈值。",
    "erdos-733": "在 n 个不同平面点上任选部分确定直线，记录各线上的点数并按非降序排列，保留重数。d(n) 是不同列表的数量。",
    "erdos-733-lower": FULL_LINES + "d(n) 允许只选部分直线，a(n) = log f(n) / √n。",
    "erdos-733-profile": FULL_LINES + "记 aₙ = log f(n) / √n。",
    "erdos-733-pencil": FULL_LINES + "g(n) 只计可使所有至少过三点的直线都经过某个配置点的列表。",
    "erdos-733-crossings": FULL_LINES + EXCEPTIONS + "h(n) 只计存在无例外点实现的列表。",
    "erdos-733-degree-two": FULL_LINES + EXCEPTIONS + "h(n) 只计存在无例外点实现的列表。",
    "erdos-733-sparse": FULL_LINES + EXCEPTIONS + "H(n,e) 只计有一种实现至多用 e 个例外点的列表。",
    "erdos-733-grid": FULL_LINES + EXCEPTIONS + "T(n) = ⌊(⌊√n⌋−1)/3⌋。",
    "erdos-733-sum": FULL_LINES + EXCEPTIONS + "B(n,e) 只计每种实现都需要超过 e 个例外点的列表。",
    "erdos-733-dense": FULL_LINES + EXCEPTIONS + "B(n,e) 只计每种实现都需要超过 e 个例外点的列表。",
    "erdos-745": COMPONENTS + "在 G(n,p) 中，每条边以概率 p 独立出现。",
    "erdos-745-window": COMPONENTS + "比较独立边模型和均匀固定边数模型，记 s = n^(2/3)，t = √s。",
    "erdos-745-ranks": COMPONENTS,
    "erdos-745-tightness": COMPONENTS + "Xₙ 是整个归一化序列。p 衡量 ℓᵖ 空间中尾项的大小。",
    "erdos-745-weak": COMPONENTS + "πⱼ 取归一化序列 Xₙ 的前 j 项，保留它们的联合分布。",
    "erdos-745-transfer": COMPONENTS + "比较边概率 λ/n 与固定 m 条边的两种模型。配对要求 (λ−1)n^(1/3) 和 (2m−n)/n^(2/3) 都趋于 t。",
    "erdos-745-curve": COMPONENTS + "临界参数 t 对应边概率 1/n + t·n^(−4/3)，或固定 ⌊(n+t·n^(2/3))/2⌋ 条边。",
    "hypergraph-containers": "给定 r 元超图，独立集不包含任何完整的超边。容器是用来覆盖独立集的顶点子集。",
    "line-containers": "在 N 个点上，任意两条直线至多共用一点。用容器覆盖所有与每条直线相交都少于 r 个点的子集。",
    "partition-growth": "p(n) 计总和为 n 的正整数多重集，即 n 的整数分拆。记 C = π√(2/3)。",
}


def dependencies(plan):
    """Remove redundant edges for display, preserving all prerequisites."""
    ancestors = {}
    parents = {}
    for name in plan.block_order:
        direct = set(plan.block_graph[name])
        indirect = set().union(*(ancestors[p] for p in direct))
        ancestors[name] = direct | indirect
        parents[name] = direct - indirect
    return parents


def project(plan, key):
    """The public part of a plan. No worker tokens, proofs or private paths."""
    numbers = {name: i for i, name in enumerate(plan.block_order, 1)}
    parents = dependencies(plan)
    targets = plan.target_declarations

    def describe(decl):
        lean = plan.declarations[decl]
        node = plan.nodes[lean["node"]]
        claim = {"name": lean["name"], "statement": node["statement"],
                 "argument": node["argument"]}
        if decl in targets:
            claim["signature"] = lean["signature"]
        if decl in plan.reused:
            claim["reuse_from"] = lean["reuse_from"]
        return claim

    blocks = []
    for name, number in numbers.items():
        claims = [describe(decl) for decl in plan.blocks[name]["declarations"]]
        blocks.append({
            "id": number, "key": name, "claims": claims,
            "name": NAMES[name] if key == CASE else claims[-1]["name"].split(".")[-1],
            "deps": sorted(numbers[p] for p in parents[name]),
        })
    data = {
        "id": key, "title": plan.case["title"], "blocks": blocks,
        "context": CONTEXT.get(key) or " ".join(
            node["statement"] for node in plan.nodes.values() if node["kind"] == "definition"
        ),
        "targets": [plan.declarations[d]["name"] for d in targets],
    }
    # Direct reuse is checked during prepare and never owns a worker slot.
    if any(d in plan.reused for d in targets):
        data["reused"] = [describe(d) for d in targets if d in plan.reused]
    return data


def library():
    records = []
    for path in sorted((ROOT / "verified").glob("*/receipt.json")):
        key = path.parent.name
        case = ROOT / "examples" / key
        check_archive(case, path.parent)
        receipt = load_json(path)
        record = project(Plan(case), key)
        actual = [c["name"] for block in record["blocks"] for c in block["claims"] if "signature" in c]
        actual.extend(c["name"] for c in record.get("reused", ()))
        if (receipt["status"] != "verified" or sorted(actual) != sorted(receipt["targets"])
                or sorted(actual) != sorted(record["targets"])):
            raise ValueError(f"Target mismatch in {key}")
        record.update(sha=receipt["solution_sha256"], toolchain=receipt["toolchain"])
        records.append(record)
    return records


def render_library():
    items = [json.dumps(record, ensure_ascii=False, separators=(",", ":"))
             for record in library()]
    payload = ",\n".join(items).replace("<", r"\u003c")
    return ("// Generated by python3 -m scripts.export_console\n"
            f"const MMLibrary = [\n{payload}\n];\n")


def snapshot():
    case = ROOT / "examples" / CASE
    archive = ROOT / "verified" / CASE
    check_archive(case, archive, require_manifest=True)
    plan = Plan(case)
    if list(plan.block_order) != list(NAMES):
        raise ValueError("Review the labels and graph layout for this revision.")
    history = sorted(
        (a for a in load_json(archive / "history.json") if a["outcome"] == "passed"),
        key=lambda a: a["finished_at"],
    )
    if sorted(a["block"] for a in history) != sorted(NAMES):
        raise ValueError("Expected one successful check per block.")
    numbers = {name: n for n, name in enumerate(plan.block_order, 1)}
    millis = {a["block"]: round(a["check_seconds"] * 1000) for a in history}
    depths, _ = longest_chains(plan, dict.fromkeys(plan.block_order, 1))
    parents = dependencies(plan)
    blocks = []
    for name, number in numbers.items():
        block = plan.blocks[name]
        claims = []
        for decl in block["declarations"]:
            lean = plan.declarations[decl]
            node = plan.nodes[lean["node"]]
            claims.append({
                "name": lean["name"], "statement": node["statement"],
                "argument": node["argument"], "line": node["source"]["lines"][0],
            })
        blocks.append({
            "id": number, "key": name, "name": NAMES[name],
            "deps": sorted(numbers[p] for p in parents[name]),
            "depth": depths[name], "ms": millis[name],
            "lines": block["estimated_lines"], "claims": claims,
        })
    receipt = load_json(archive / "receipt.json")
    return {
        "case": CASE, "version": receipt["solution_sha256"][:12],
        "targets": len(receipt["targets"]), "tasks": blocks,
        "history": [numbers[a["block"]] for a in history],
    }


def render():
    # External classic script also works from file:// without an HTTP server.
    data = json.dumps(snapshot(), ensure_ascii=False, indent=2).replace("<", r"\u003c")
    return ("// Generated by python3 -m scripts.export_console\n"
            f"const MMCase = {data};\n"
            'if (typeof module !== "undefined") module.exports = MMCase;\n')


if __name__ == "__main__":
    fixture, catalog = render(), render_library()
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    OUTPUT.write_text(fixture, encoding="utf-8")
    LIBRARY.write_text(catalog, encoding="utf-8")
