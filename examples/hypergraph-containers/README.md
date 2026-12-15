# Campos–Samotij 超图容器定理 A

[独立题面](target-spec.lean) · [证明思路](derivation.md) · [执行图](PROOF_GRAPH.md) · [论文引理与 Lean 声明对照](references.md)

给定有限顶点集 $U$ 以及由不同的 $r$ 元子集构成的超图 $H$。若 $I\subseteq U$ 不包含任何一条边，称 $I$ 为独立集。问题是怎样用一小段信息记录 $I$，使得解码后得到的集合 $C$ 包含 $I$，同时保留足以约束 $C$ 的结构。

## 结论

设 $r\ge1$ 且 $0<p\le 1/(8r^2)$。[定理 A](https://arxiv.org/pdf/2408.06617v2#page=3)在本例对应 `HC.theorem_A`。存在指纹族、编码函数 $g$ 和解码函数 $f$，满足下列条件。

- 每个独立集 $I$ 都有指纹 $S=g(I)\subseteq I$，且 $I\subseteq C=f(S)$。
- 每个指纹满足 $|S|\le 8r^2p|U|$。
- 每个容器 $C$ 都有一个覆盖超图 $G$。每条完全落入 $C$ 的原边都包含一条 $G$ 的边。每条新边有 2 到 $r$ 个顶点，且 $\sum_{B\in G}p^{|B|}\le p|C|$。

`HC.stable` 证明还可让同一个解码器在 $S\subseteq J\subseteq I$ 上始终输出 $C$。`HC.containers` 给出便于迭代的计数界

$$
\#\{C\}\le (|U|+1)^{\lfloor 8r^2p|U|\rfloor}.
$$

该结论本身没有规定每个容器必须缩小。实际应用要利用原超图的几何或组合结构，证明过大的容器无法拥有这样轻的覆盖。

## 算法中的两个关键量

查询 $L\subseteq I$ 时，肯定分支把 $L$ 记入指纹，并把选中的边删去 $L$ 后加入超图。否定分支将 $L$ 自己作为新边。随后清除所有包含新边的旧边。

1. **剩余独立集数。** 新边是某条旧边的真子集，更新前因反链条件而独立，更新后失去独立性。每次递归都能严格减小该数。
2. **低层总权重 $P$。** 统计所有小于 $r$ 的边。每次更新删除的低层权重至多为新增权重的一半。肯定回答使 $8r^2P$ 至少增加 $|L|$。终态有 $P\le p|U|$，故可控制指纹长度。

例如两条边 $\{0,1\},\{0,2\}$ 对查询集合 $\{0\}$ 的差集恰为两条单点边。肯定分支可以排除顶点 1 和 2，否定分支可以排除顶点 0。[附加检查](statement-check.lean)验证这个差集运算以及其他边界情形。

## 验收与复现

在 Lean 4.30.0 上从基础定义和 Mathlib 出发完成 43 条声明。25 个任务首轮通过，6 个独立目标和 6 个附加例子均通过。严格追踪的 71 条直接依赖与单文件预检一致。已检查传递公理，逐模块重放 4 个项目模块。未运行 Comparator。

[Lean 成品](../../verified/hypergraph-containers/Solution.lean) · [验收回执](../../verified/hypergraph-containers/receipt.json) · [实际依赖](../../verified/hypergraph-containers/dependencies.json) · [公理](../../verified/hypergraph-containers/axioms.log) · [文件清单](../../verified/hypergraph-containers/manifest.json)

从项目根目录执行以下命令。首条 Python 命令可单独离线核对归档。整案复现时请使用新的运行目录。

```sh
P=examples/hypergraph-containers
R=.math-miner/hypergraph-containers-replay
A=verified/hypergraph-containers
python3 -m math_miner check-archive "$P" "$A" --require-manifest
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P/proofs" --jobs 2 --order depth
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```
