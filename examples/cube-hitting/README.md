# 同时击中一族相交集合的概率

[题面](target-spec.lean) · [逐步推导](derivation.md) · [依赖图](PROOF_GRAPH.md) · [来源与适用范围](references.md)

从 $U$ 的所有子集中均匀选一个 $X$。给定 $S_i\subseteq U$，下标 $i\in I$。称两个不同下标为邻居，当且仅当对应集合相交。要估计 $X$ 同时击中全部集合的概率。

## 可直接使用的结论

假设 $p\ge0$，每个下标满足

$$
p2^{|S_i|}\le1,\qquad
\sum_{j\sim i}p2^{|S_i\cap S_j|}\le\tfrac12.
$$

那么 `CubeHit.count` 和 `CubeHit.exp_count` 给出

$$
\Pr(\forall i,\ X\cap S_i\ne\varnothing)
\le (1-p/2)^{|I|}\le \exp(-p|I|/2).
$$

在 Lean 中两条声明分别给出相应的计数界，右边都乘以总样本数 $2^{|U|}$。保留每个位的概率固定为 $1/2$。参数 $p$ 只用来调节漏选权重。

当集合大小至多 $t$、不同下标的交集大小至多 $d$，每个下标至多有 $D$ 个邻居时，`CubeHit.degree_bound` 只需验证 $p2^t\le1$ 和 $Dp2^d\le 1/2$。

## 两个相交集合

取 $S_1=\{0,1\}$，$S_2=\{1,2\}$。三点的八个子集中，包含 1 的四个子集都击中二者，另有 $\{0,2\}$，因此答案为 $5/8$。取 $p=1/4$，两个条件都恰好取等号。乘积上界为 $49/64$。若误以为两次击中独立，会得到 $9/16$，小于真实值。[附加例子](statement-check.lean)在 Lean 中枚举样本，另检查空下标集、空集合、重复集合和不相交集合。

## 为什么能保留相交的集合

对每个漏选事件赋权 $b_i=p2^{|S_i|}$，其余样本上令 $b_i=0$。在加入下标 $i$ 时，将旧乘积 $\prod_j(1-b_j)$ 按是否为邻居拆为 $AB$。非邻居部分 $A$ 忽略 $S_i$ 内的位，故 $\mathbb E[b_i A]=p\mathbb E[A]$。每个邻居抵消的量至多为 $p^2 2^{|S_i\cap S_j|}\mathbb E[A]$。总抵消至多一半，故每步总权重保留至多 $1-p/2$ 的比例。

[第 43 批的完整设计](../erdos-664-block-design/README.md)先选出少量互不相交的直线交集。这里可以同时处理大量直线，但必须另证每个集合的邻居数量和局部相关量满足条件。此案例没有假定射影平面的几何结论。

## 验收与复现

18 条声明分为 12 个任务，首轮全部通过。7 项独立题面和 6 个额外例子均通过。严格追踪得到 23 条直接依赖，和单文件预检一致。Lean 4.30.0 已检查传递公理并逐模块重放 4 个项目模块。未运行 Comparator。

[Lean 成品](../../verified/cube-hitting/Solution.lean) · [验收回执](../../verified/cube-hitting/receipt.json) · [实际依赖](../../verified/cube-hitting/dependencies.json) · [公理](../../verified/cube-hitting/axioms.log) · [文件清单](../../verified/cube-hitting/manifest.json)

从项目根目录执行以下命令。首条 Python 命令可单独离线核对归档。整案复现时请使用新的运行目录。

```sh
P=examples/cube-hitting
R=.math-miner/cube-hitting-replay
A=verified/cube-hitting
python3 -m math_miner check-archive "$P" "$A" --require-manifest
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P/proofs" --jobs 2 --order depth
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```
