# Erdős #745 扩展 · 序列的紧性阈值与极限样本

[全排名界](../erdos-745-ranks/README.md)可以同时控制所有存在的连通分量。本例把估计推进到无限序列的分布。将分量按顶点数降序排列，保留并列，缺项补零，取

$$
X_n(i)=n^{-2/3}L_{i+1},\qquad i=0,1,2,\ldots
$$

空图对应零序列。固定 $A\ge0$，每次可以选独立边模型 $G(n,\lambda/n)$，其中 $|\lambda-1|\le A n^{-1/3}$，或均匀固定边数模型 $G(n,m)$，其中 $|m-n/2|\le A n^{2/3}$ 且层非空。有限小图的边概率截断到 $[0,1]$。$p$ 始终指序列空间的指数。

## 结论

| 题面 | 含义 |
| --- | --- |
| `coordinate`、`compactDomination` | 给出坐标公式。若逐坐标受某个 $p$ 次幂可和的权重支配，则对应的闭盒在 $\ell^p$ 范数拓扑下紧。 |
| `commonCompact`、`independentClosure`、`fixedClosure`、`tightHilbert` | $p>3/2$ 时，对每个误差都有一个紧集同时覆盖两模型在所有图阶和参数下至少 $1-\varepsilon$ 的质量。两族概率测度均有弱紧闭包，包括 $p=2$ 的情形。 |
| `independentIff`、`fixedIff` | 对 $1\le p<\infty$，两种模型的分布族分别紧当且仅当 $p>3/2$。 |
| `escapeFixed`、`escapeIndependent` | $1\le p\le 3/2$ 时，对每个固定 $M$，$\Pr(\lVert X_n\rVert_p>M)$ 在所有合法窗内参数上一致趋于 1。 |
| `borderlineGrowth` | $p=3/2$ 时，$\lVert X_n\rVert_p^p=\Theta_{\mathbb P}(1+\log n)$。上、下两常数可由两种模型共用。 |
| `subsequenceCriterion` | 图阶趋于无穷且每项最终来自窗内时，即使逐项切换模型，存在弱收敛子序列也等价于 $p>3/2$。 |
| `limitProfile`、`limitIndex`、`criticalHilbert` | 任意这样的弱极限几乎处处满足下述整列双边界与精确可和指数。临界 $G(n,1/n)$ 在 $\ell^2$ 中存在这样的子序列。 |

极限分布中，几乎每条序列 $x$ 都单调不增，并有**可依赖于该样本**的 $0<c<C$，使得所有 $r\ge1$ 同时满足

$$
c r^{-2/3}\le x_{r-1}\le C r^{-2/3}.
$$

在同一个满测集上，对每个实数 $q>0$ 有 $\sum_i |x_i|^q<\infty$ 当且仅当 $q>3/2$。这是对所有可能的子序列极限的约束。是否整列收敛、以及如何由布朗游程描述极限，仍需进一步论证。

## 三个关键步骤

1. 由联合排名上界用 $w_i(C)=C(i+1)^{-2/3}$ 支配全部坐标。坐标闭区间的乘积紧，幂次可和性允许用支配收敛得到映入 $\ell^p$ 的连续性。再用 Prokhorov 定理处理分布。
2. 当 $p\le 3/2$，用前四分之一排名控制范数的有限和，下界包含调和级数。端点另有 $1+\log n\le5H_{\lfloor n/4\rfloor}$ 和 $H_n\le1+\log n$。固定边数的零窗宽只取偶数图阶 $2k$、中心层 $k$ 证明不紧，避免对空层取概率。
3. 把单调性和前 $k$ 项的约束写成闭集。概率下界使用的 $c,C$ 对所有 $k$ 相同。先传到弱极限，再对 $k$ 取递减交。这样可和指数的比较可在每条满足双边界的样本上同时完成。

[推导](derivation.md) · [文献与移植归属](references.md) · [证明图](PROOF_GRAPH.md) · [独立题面](target-spec.lean) · [额外边界检查](statement-check.lean) · [成品](../../verified/erdos-745-tightness/Solution.lean)

## 复现

```sh
P=examples/erdos-745-tightness
R=.math-miner/reproduce-tightness
python3 -m math_miner fetch "$P"
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --keep-going
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" verified/erdos-745-tightness --run "$R" --require-manifest
```

本例有 54 个数学节点、69 条 Lean 声明、27 块、15 个独立目标。声明中 12 项复用、19 项用于衔接、38 项本地证明。[实际依赖](../../verified/erdos-745-tightness/dependencies.json)中有 116 条边，所有声明均可从目标回溯。Lean 4.30.0，Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`。已做 Lean 内核、公理及本地模块重放检查，未运行 Lake Comparator。
