# Erdős #745 扩展 · 临界随机图所有分量的联合排名界

设 $L_r$ 是按顶点数降序排列的第 $r$ 大连通分量的阶。并列的分量分别计数，缺项补零，$L_0=0$。固定窗宽 $A\ge 0$ 和误差 $\varepsilon>0$。存在只依赖于这两者的 $0<c<C$ 和 $N$，使得所有 $n\ge N$ 以及窗内的每个合法参数都满足

$$
\Pr\left(\forall\,1\le r\le n,\quad L_r>0\implies
c(n/r)^{2/3}\le L_r\le C(n/r)^{2/3}\right)\ge 1-\varepsilon .
$$

一次抽图，所有存在的排名同时满足这些界。窗内的参数可以随 $n$ 变化。两个模型各自有这样的保证，常数允许随模型变化。

| 模型 | 参数范围 | 可以略去 $L_r>0$ 条件的排名 |
| --- | --- | --- |
| 均匀固定边数 $G(n,m)$ | $\lvert m-n/2\rvert\le A n^{2/3}$ | 前 $n-m$ 名。确定性地有至少 $n-m$ 个分量。 |
| 独立边 $G(n,\lambda/n)$ | $\lvert\lambda-1\rvert\le A n^{-1/3}$ | 任给 $0<\alpha<1/2$，前 $\lfloor\alpha n\rfloor$ 名以所需概率同时满足。阈值可依赖 $\alpha$。 |

这是对 [#745 第二名](../erdos-745/README.md)及[统一临界窗](../erdos-745-window/README.md)的扩展。文献、外部模块与实际推导的分工见[来源说明](references.md)。没有借此识别整个序列的极限分布。

## 关键推导

1. **避开排名的非单调性。** 加边可能合并多个大分量。改跟踪分量阶至少为 $k$ 的顶点数 $V_k$，用两个门槛的体积差来控制排名。Lean 单独证明阈值计数与排序对应。
2. **控制同一张图里的波动。** 给定一个根恰落在某个分量的事件只由内部和边界的边决定。补集的内部边仍独立。令 $X=V_k-V_b$，由此得到 $\mathbb E[(X-\mathbb E V_k)^2]\le (b+\mathbb E V_b)\mathbb E V_k$。
3. **给无穷多档分配有限误差。** 取 $r=8^i$，上下界的误差预算按 $2^{-i}$ 衰减。把过大分量的例外统一扣除一次，用相邻两档夹住其间所有排名。对整组单调事件应用边数夹逼，再用条件化传回独立边模型。
4. **对齐两种图表示。** 证明端点对集合按阈值计数得到的整列，和简单图降序表的整列同分布。这一步允许取整列的任意事件。

[推导笔记](derivation.md) · [证明图](PROOF_GRAPH.md) · [独立题面](target-spec.lean) · [实际引用](../../verified/erdos-745-ranks/dependencies.json) · [Lean 成品](../../verified/erdos-745-ranks/Solution.lean)

## 复现与验收

```sh
P=examples/erdos-745-ranks
R=.math-miner/reproduce-ranks
python3 -m math_miner fetch "$P"
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --keep-going
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" verified/erdos-745-ranks --run "$R"
```

Lean 4.30.0，Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`。从上一案例抽取 74 条声明并构建 `PriorWindow`。34 个外部支持模块由来源锁约束，下载和编译方式见[临界窗复现说明](../erdos-745-window/README.md)。

本例 72 个数学节点，98 条声明中有 24 项复用、10 项衔接、64 项本地证明。30 块全部首轮通过。[11 项独立题面核对](../../verified/erdos-745-ranks/receipt.json)包括三个确定性结果、每个模型的逐排名和两类联合估计，以及两种端点对结论。追踪到 177 条实际引用，全部声明可从最终目标回溯。39 个工程模块通过 leanchecker 重放。未运行 Lake Comparator。
