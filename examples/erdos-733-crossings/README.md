# Erdős #733 · 每个配置点至多属于两条大直线

取平面上 $n$ 个点，列出所有至少含两点的不同直线，把每条直线上的点数从小到大排列。称至少含三个点的直线为大直线。$f(n)$ 计数所有这样的列表。$h(n)$ 只计数具有以下见证的列表，即存在一种实现，使每个配置点至多属于两条大直线。这允许两条大直线共享一个点。

## 12 个点的例子

取三条组成三角形的直线，在每条直线上再放三个点，避开额外的三点共线关系。共有 12 个点，三条大直线各有 5 个点。如果三条线都经过同一个配置点，就需要至少 $1+3(5-1)=13$ 个点。这里比较的是完整列表能否有另一种共点实现。

同样的论证给出所有 $n=m+12$ 的例子，三条大直线大小为 $5,5,m+5$。结合[共点子族的精确计数](../erdos-733-pencil/README.md)，可得

$$f(n)>p(n-1)\qquad(n\ge12).$$

这个结论没有确定首次出现严格不等式的最小点数。

## 可重复使用的构造

对取值介于 0 与 $k$ 之间的两个多重集 $A,B$，记 $H(A,i)$ 为 $A$ 中严格大于 $i$ 的部件个数。只要 $v\ge3$ 且每个 $i$ 都有 $H(B,i)\le H(A,i)$，就可实现如下全部大直线。

- $k$ 条主线的大小为 $k+2+H(A,i)$，其中 $0\le i<k$。
- 对每个 $j\in B$，有一条大小为 $v+j$ 的副线。部件重数保留。
- 所需点数恰为 $\binom{k}{2}+3k+\sum A+v|B|$。多余预算可用不产生额外大直线的点补齐。

关键引理是从所有可能的斜率中避开旧点对的有限个方向，再从所有截距中避开旧点和旧线交点。新主线能够与每条旧大直线各共享一个新点。Lean 同时核对了旧二点线不会因此变成三点线，以及每一步的点数。

## 计数上界

按配置点计数入射对，大直线大小之和至多为 $2n$。把这部分列表用 1 补到 $2n$，得到一份整数分拆。给定 $n$，可用[点对总数](../erdos-733-profile/README.md)还原二点线重数。因此 $1\le h(n)\le\min(f(n),p(2n))$。上界 $p(2n)$ 只适用于这个受限子族。[同组分拆配对](../erdos-733-degree-two/README.md)证明 $\log h(n)/\sqrt n$ 的极限恰为 $2\pi/\sqrt 3$。

[原文与灵感来源](references.md) · [推导](derivation.md) · [依赖图](PROOF_GRAPH.md) · [独立题面](target-spec.lean) · [附加例子](statement-check.lean)

## 复现

保留同一仓库内上游案例与归档，在根目录执行以下命令。新运行与新导出须使用尚未创建的目录。已有可信的共点案例运行时，可在 prepare 后附加 `--reuse-build` 及其路径。

```sh
P=examples/erdos-733-crossings
R=.math-miner/crossings-run
A=.math-miner/crossings-export
python3 -m math_miner plan "$P"
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner discover "$R" "$P"/proofs
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --order depth --keep-going
python3 -m math_miner export "$P" "$R" "$A" --leanchecker
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```

## 实际验收

43 个数学节点、42 条声明、16 个任务。[验收回执](../../verified/erdos-733-crossings/receipt.json)包含 12 项独立题面，另有 6 项附加例子。全部任务首轮通过，51 条[实际依赖](../../verified/erdos-733-crossings/dependencies.json)与候选预检一致。

[完整证明](../../verified/erdos-733-crossings/Solution.lean) · [公理审计](../../verified/erdos-733-crossings/axioms.log) · [12 个模块重放](../../verified/erdos-733-crossings/leanchecker-modules.log) · [文件清单](../../verified/erdos-733-crossings/manifest.json)。本次未运行 Lake Comparator。
