# Erdős #745 扩展 · 对所有实参数选同一条收敛子列

[上一案例](../erdos-745-transfer/README.md)给定一个临界参数 $t$，选择一条适用于两个模型和所有指数的子列。本例证明可以**先选定一条子列，再让 $t$ 遍历全部实数**。这条子列还可以从任意图阶趋于无穷的序列中抽取。

给每个有标号图的连通分量按阶降序排列，保留并列，缺位补零，每项除以 $n^{2/3}$。在任意有限 $p>3/2$ 下，把这条随机序列看成 $\ell^p$ 中的随机元素。令 $\mu_n(t)$ 和 $\nu_n(t)$ 为以下两个模型给出的分布。

| 模型 | 参数 |
| --- | --- |
| 独立边 | $p_{\rm edge}=1/n+t n^{-4/3}$ |
| 固定边数 | $m=\lfloor(n+t n^{2/3})/2\rfloor$ |

这里的写法适用于充分大的 $n$。在每个固定紧参数集上，边概率和取整边数最终都合法。

## 通过验收的结论

- **公共子列。** 存在严格递增的图阶 $n_j$，对每个有限 $p>3/2$ 都有一族弱连续的概率分布 $\rho_p(t)$。同一个 $t$ 下各指数对应的坐标过程同分布。沿这条子列，两个模型在任意紧参数集 $K$ 上同时满足

$$
\sup_{t\in K}\max\{d_{\rm LP}(\mu_{n_j}(t),\rho_p(t)),\ d_{\rm LP}(\nu_{n_j}(t),\rho_p(t))\}\longrightarrow0 .
$$

- **移动参数。** 取同一子列中任意趋向无穷的下标，允许每一项在两个模型间切换。只要对应的临界参数趋向 $t$，分布就趋于 $\rho_p(t)$。固定边数的实际参数为 $(2m-n)n^{-2/3}$，取整导致的参数误差至多 $2n^{-2/3}$。
- **无条件的渐近等度连续性。** 对全部充分大的图阶，只要一个临界参数属于给定紧集，另一个参数与它足够接近，两种分布的距离就足够小。两个模型可分别选择。此结论适用于整个序列。
- **全序列的等价判据。** 可以取 $n_j=j$ 当且仅当每个有理参数下，独立边模型中每个固定有限前缀的联合分布收敛。此处说的是前缀作为一个随机向量的联合分布。

证明先在有理参数上利用可数乘积的紧性，随后用有界测试期望的 $10L|t-u|$ 估计确定每个实参数处的极限，再把极限传到其他指数。这里 $L$ 是对[前例观测量](../erdos-745-transfer/README.md)的有限组坐标作测试的 Lipschitz 常数。此式没有给出 Lévy–Prokhorov 距离本身的线性速率。

**尚待证明**的部分包括全序列判据中前缀收敛的实际成立、极限的布朗游程表示、不同参数之间的联合分布及路径收敛。[文献与边界](references.md) · [推导](derivation.md) · [任务图](PROOF_GRAPH.md)

## 复现

```sh
P=examples/erdos-745-curve
R=.math-miner/reproduce-curve
python3 -m math_miner fetch "$P"
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner discover "$R" "$P"/proofs
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --keep-going
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" verified/erdos-745-curve --run "$R" --require-manifest
```

[独立题面](target-spec.lean) · [检查](statement-check.lean) · [Lean 证明](../../verified/erdos-745-curve/Solution.lean) · [回执](../../verified/erdos-745-curve/receipt.json) · [清单](../../verified/erdos-745-curve/manifest.json)

56 个数学节点、64 条 Lean 声明，21 条复用、11 条接口衔接与 32 条本地证明。19 个任务首轮通过，16 个独立目标通过，预检和验收记录的 99 条实际引用一致。Lean 4.30.0，锁定 Mathlib，43 个模块已用 leanchecker 重放。未运行 Lake Comparator。
