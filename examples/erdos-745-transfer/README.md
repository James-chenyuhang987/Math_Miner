# Erdős #745 扩展 · 两种临界图模型的整列分布比较

按大小降序排列连通分量，保留并列、缺项补零，除以 $s=n^{2/3}$。考虑独立边图 $G(n,l_n/n)$ 和均匀固定边数图 $G(n,m_n)$ 中这个序列的分布 $\mu_n,\nu_n$。对任意有限 $p>3/2$，在 $\ell^p$ 中证明了

$$
(l_n-1)n^{1/3}\to t,\quad (2m_n-n)/s\to t
\quad\Longrightarrow\quad d_{\rm LP}(\mu_n,\nu_n)\to0.
$$

这里 $d_{\rm LP}$ 为 Lévy–Prokhorov 距离。特别地，$G(n,1/n)$ 与 $G(n,\lfloor n/2\rfloor)$ 满足此结论。奇数阶的取整误差已计入。[论文参数的来源](references.md) · [独立题面](target-spec.lean)

## 能推出什么

- 沿任意趋于无穷的下标，给定任何候选概率分布，一边弱收敛到它当且仅当另一边也弱收敛到它。所有有界连续实函数在两边的期望之差趋零。这些结论还适用于有界窗内临界参数振荡的情形，只要求 $m_n$ 与平均边数相差 $o(s)$。
- 固定实数 $t$ 后，可以先选出一条严格递增的子列和一个坐标过程概率分布。对每个有限 $p>3/2$，都存在一个 $\ell^p$ 上的概率分布，在所有满足上式的配对参数下，两模型沿所选子列都收敛到它。各个指数下的坐标过程同分布。
- 这些结果没有识别极限分布，也没有给出全序列弱收敛的存在性。仅凭分布距离趋零不能断言在任意给定耦合下两个样本的范数差趋零。

## 排名会下降，如何比较

加边把两个阶数为 $a,b$ 的分量合并时，第 $r$ 大分量的阶 $L_r$ 可能减小。例如两条互不相交的边被连成一条四顶点路径，第二名从 2 变为 0。令 $T=\sum_i L_i^2$，并约定 $L_0=0$。对每一名都有

$$
-ab\le\Delta L_r^2\le3ab,\qquad \Delta T=2ab,\qquad 0\le\Delta(T+L_r^2)\le5ab.
$$

用 $S_r=(T+L_r^2)/(s^2+T+L_r^2)$ 把变化压到有界区间。第零项能恢复总平方和，其余各项恢复各排名。证明中把它延伸到整个实 $\ell^2$，用带符号平方保留负坐标，从而得到连续单射。对边数层作双计数，再按边数条件化，就能得到显式的有限图估计。

若 $n\ge6$、$0\le l\le2$、$4m\le3n$，取任意有限组 $S$ 坐标和其上的 $L$-Lipschitz 函数 $f$，要求 $|f|\le M$。记 $\bar m=(n-1)l/2$，则

$$
|\mathbb E_{l}f(S)-\mathbb E_m f(S)|
\le(\sqrt{n}+|\bar m-m|)(20L+8M)/s .
$$

这个速率针对上述特殊测试。推广到一般有界连续函数及分布距离时使用紧性和唯一性，没有沿用这个速率。[逐步推导](derivation.md) · [证明图](PROOF_GRAPH.md)

## 验收和复现

[Lean 成品](../../verified/erdos-745-transfer/Solution.lean) · [15 项验收回执](../../verified/erdos-745-transfer/receipt.json) · [附加检查](statement-check.lean) · [真实引用](../../verified/erdos-745-transfer/dependencies.json) · [清单](../../verified/erdos-745-transfer/manifest.json)

85 个数学节点对应 119 条 Lean 声明，含 22 条直接复用、16 条接口衔接和 81 条本地证明。37 个任务均在首轮通过。183 条实际引用完整，42 个项目模块通过 leanchecker。Lean 4.30.0，Mathlib 固定为 `c5ea00351c28e24afc9f0f84379aa41082b1188f`。未运行 Lake Comparator。

```sh
P=examples/erdos-745-transfer
R=.math-miner/reproduce-transfer
python3 -m math_miner fetch "$P"
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --keep-going
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" verified/erdos-745-transfer --run "$R" --require-manifest
```
