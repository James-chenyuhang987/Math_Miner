# Erdős #745 扩展 · 从有限段联合分布到整列弱收敛

将连通分量按大小降序排列，保留并列、缺项补零，除以 $n^{2/3}$，得到随机序列 $X_n$。沿用[紧性案例](../erdos-745-tightness/README.md)中的两个临界窗。固定 $A\ge0$，图阶趋于无穷，每一项最终在窗内。对每个有限 $p\ge1$，Lean 同时证明了以下两件事等价。

1. $X_n$ 在 $\ell^p$ 中有唯一的弱极限分布。
2. $p>3/2$，且对任意固定 $k$，前 $k$ 个坐标作为一个随机向量，其联合分布弱收敛。

不必预先指定候选极限，也无需假设各有限段极限之间的相容性。只知道每一名的边缘分布仍不足以应用这里的条件。

## 证明中的几个选择

- 先从有紧闭包的概率测度族取弱收敛子列，得到实际的候选测度。连续投影给出每个前缀的分布。任一有限指标集都包含在某个前缀中，投影极限唯一性给出实数乘积空间中的同分布。最后由可测嵌入拉回有限指数的序列空间。
- 用子列判据提升到原序列。选任意趋于无穷的下标列，再抽一个弱收敛子列。上述唯一性确保其极限就是候选测度。
- 在两个指数下采用**相同的模型和参数**，每个有限坐标向量逐图相同。因此若其中一个空间里已收敛，另一个有限 $q>3/2$ 的空间里也收敛，极限的坐标过程同分布。
- 对临界 $G(n,1/n)$，先在 $\ell^2$ 选出一条子列，再对所有有限 $q>3/2$ 使用同一条子列。整个结论共用一个坐标过程概率测度。这里不需要对不可数个指数作对角化。
- 若各前缀联合分布确实收敛，则总幂和 $\sum_i |X_n(i)|^p$ 经过任意有界连续函数后的期望也收敛。无界矩收敛需要额外条件。

以上结果给出收敛判据，尚未证明实际每个前缀在全序列上的收敛，也没有识别布朗游程极限。参见[来源说明](references.md)。

## 验收与复现

[数学推导](derivation.md) · [证明图](PROOF_GRAPH.md) · [独立规格](target-spec.lean) · [目标与边界检查](statement-check.lean) · [归档](../../verified/erdos-745-weak/manifest.json)

```sh
P=examples/erdos-745-weak
R=.math-miner/reproduce-weak
python3 -m math_miner fetch "$P"
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --keep-going
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" verified/erdos-745-weak --run "$R" --require-manifest
```

29 个数学节点、32 条 Lean 声明、9 个任务块、10 个独立目标。9 项直接复用、10 项衔接和 13 项本地证明。[45 条实际引用](../../verified/erdos-745-weak/dependencies.json)全部与计划相符。Lean 4.30.0 和 Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`，41 个工程模块通过 leanchecker 重放。未运行 Lake Comparator。
