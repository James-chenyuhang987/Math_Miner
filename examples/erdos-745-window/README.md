# Erdős #745 · 固定边数与独立边模型的统一临界窗

[逐步推导](derivation.md) · [依赖图](PROOF_GRAPH.md) · [独立题面](target-spec.lean) · [文献和 Lean 来源](references.md) · [成品](../../verified/erdos-745-window/Solution.lean) · [验收回执](../../verified/erdos-745-window/receipt.json)

记 $s=n^{2/3}$、$t=\sqrt{s}$，$L_2$ 是按大小排序的第二大连通分量顶点数。上一案例解决了 [独立边临界点和固定非临界参数](../erdos-745/README.md)。这里让参数随 $n$ 变化。

## 两项统一估计

对任意固定 $A\ge0$ 和 $\varepsilon>0$，在下列两个模型中分别存在只依赖于 $A,\varepsilon$ 的 $0<c<C$ 和自然数 $N$，使每个 $n\ge N$ 及窗内的**每一个**参数都满足

$$\Pr(c s\le L_2\le C s)\ge 1-\varepsilon.$$

| 模型 | 窗口 | Lean 声明 |
| --- | --- | --- |
| 在所有 $m$ 边标号简单图中均匀抽取 | $0\le m\le {n\choose2}$ 且 $\lvert m-n/2\rvert\le As$ | `uniform_window` |
| 每条边以相同概率 $p=\lambda/n$ 独立出现 | $\lvert\lambda-1\rvert\le A/t$，即 $\lvert p-1/n\rvert\le A n^{-4/3}$ | `near_independent` |

两个模型的常数可以不同。统一性来自先选定常数和起点，再量化边数或边概率。对于端点对表示的图，若可行边数序列满足 $(2M_n-n)/s\to u\in\mathbb R$，则 `pair_window` 也得到相同的概率阶。此处没有得到完整的极限分布或五区间演化定理。

## 为什么要分两侧传递

加一条边会把两个分量合为一个，可能降低 $L_2$。例如，两个孤立顶点加边后，$L_2$ 从 1 变成 0。直接对 $L_2$ 使用递增事件比较会丢失证明依据。

1. 在上侧独立边图中，证明出现大小至少 $Cs$ 的分量的概率很小。按路径长度分解根分量，偏移参数 $\lambda_+=1+B/t$ 对长为 $h\le t$ 的路径至多引入 $e^B$ 的因子。
2. 在下侧独立边图中，数大小介于 $k$ 与 $2k$ 的树分量。对 $\lambda_-=1-B/t$，树分量均值至少保留临界点的 $\exp(-4B^2-8B)$ 倍。用不交顶点集的组合估计抵消缺边相关性，再对树数量偏离均值一半使用二阶矩。
3. 令 $V_k$ 为所在分量大小至少 $k$ 的顶点总数。事件 $V_k>Cs$ 和存在大小至少 $\lceil Cs\rceil$ 的分量都随加边递增。取 $B=4(A+2)$，用局部 LYM 比较层概率，再用边数集中将两项估计传到相同的 $m$ 边层，每侧附加误差至多 $1/t$。
4. 同时有 $V_k>Cs$ 且最大分量小于 $\lceil Cs\rceil$ 时，至少需要两个大小不小于 $k$ 的分量。取 $k=\lfloor a^2s\rfloor$。在 [window-bound](proofs/window-bound.json) 的显式条件下，失败率至多 $2\delta+2/t$。先定 $\delta=\varepsilon/4$，再选大 $C$、小 $a$ 和统一的 $N$。
5. 按边数分解任意事件，在窗口内套用固定边数结论，窗口外使用切比雪夫界，从而得到独立边统一估计。

## 验收目标

11 项独立规格逐一比较。前三组提供可用于其他图论命题的基础结果。

| 声明 | 内容 |
| --- | --- |
| `binomial`、`conditional`、`mixture` | 边数的二项分布、正概率条件化、任意事件的全概率分解 |
| `chebyshev`、`critical_variance_bound` | 边数集中和临界点方差至多 $n/2$ |
| `transfer`、`good_slice` | 窗内逐层上界传回独立边模型，及从小总概率推出存在好层 |
| `uniform_window`、`near_independent` | 上述两个统一估计 |
| `pair_probability`、`pair_window` | 两种图表示的第二名同分布，端点对模型下临界序列的双边概率阶 |

`pair_probability` 对 $L_2$ 的任意事件成立，包括不合法边数的零质量约定。端点对版本采用 $u<v$ 的唯一代表，用邻接关系的自反传递闭包定义连通性，对不同的分量支持集计数。Lean 验证了这样求得的第二名与按重数排序、缺项补零的定义相同。

## 复现

```sh
python3 -m math_miner fetch examples/erdos-745-window
python3 -m math_miner prepare examples/erdos-745-window .math-miner/window-run
python3 -m math_miner replay .math-miner/window-run examples/erdos-745-window/proofs --jobs 2 --keep-going
python3 -m math_miner check-archive examples/erdos-745-window verified/erdos-745-window --run .math-miner/window-run
```

可在 `fetch` 后加 `--from-dir /path/to/lean-proofs/src/latest`，在 `prepare` 后加 `--reuse-dependencies .math-miner/erdos-745-verified/lean`。锁定 34 个模块，使用 Lean 4.30.0 与 Mathlib 提交 `c5ea00351c28e24afc9f0f84379aa41082b1188f`，未运行 Lake Comparator。

共 58 个数学节点、90 条声明和 38 个任务块。7 项直接复用、15 项为适配连接、68 项为本地证明项。这些数字反映实现分工。所有数学来源与改动均应结合 [来源说明](references.md) 阅读。
