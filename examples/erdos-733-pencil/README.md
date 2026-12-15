# Erdős #733 · 共点直线列表的精确计数与分拆常数

给定 $n$ 个平面点，按大小排列这组点确定的**全部不同直线**所含的点数，保留相同大小的重数。令 $f(n)$ 为这样得到的不同列表数。在其中选出至少有一种实现满足下列条件的列表，记其数量为 $g(n)$。

> 能从这组点中选出一个中心，使每条至少含 3 个配置点的直线都经过它。

条件落在列表的某个几何实现上。同一个列表的其他实现可以不满足这个条件。若没有三点共线，配置中的任何点都可以作为中心。

## 精确计数

记 $p(n)$ 为整数分拆数，包括 $p(0)=1$。我们证明了

$$
g(n+1)=p(n)\le f(n+1)\qquad(n\ge0).
$$

例如分拆 $10=1+1+2+2+4$ 用一个中心和十个其他点实现。每个部件各占一条过中心的直线，并避免额外的三点共线。保留大小至少为 3 的直线后得到 $[3,3,5]$。完整列表另含 $\binom{11}{2}-2\binom32-\binom52=39$ 个 2。

| 步骤 | 如何还原 |
| --- | --- |
| 取出列表中的每一项 $k\ge3$ | 去掉中心，恢复大小 $k-1$ 的一个部件。相同的 $k$ 分别计数。 |
| 补齐总和 $n$ | 剩下的非中心点各对应一个大小为 1 的部件。 |
| 核对完整列表 | 两个不同点恰好确定一条直线。[点对计数公式](../erdos-733-profile/README.md)唯一确定有多少个 2。 |

因此，对已有的 $n+1$ 点完整列表 $X$，存在上述共点实现的充要条件是 $\sum_{k\in X,\,k\ge3}(k-1)\le n$。一个方向使用不同直线去掉中心后互不相交，另一方向把恢复的分拆重新实现为配置。

## 对原文极限问题的推进

令 $C=\pi\sqrt{2/3}$。结合[整数分拆的对数渐近](../partition-growth/README.md)得

$$
\lim_{n\to\infty}\frac{\log g(n)}{\sqrt n}=C
\quad\text{且}\quad
\liminf_{n\to\infty}\frac{\log f(n)}{\sqrt n}\ge C.
$$

因此对任意 $c<C$，有 $\exp(c\sqrt n)<f(n)$ 最终成立。Lean 也核对了 $\sqrt2\log 4<2<C$，从而严格改进了[矩形多重集构造](../erdos-733-lower/README.md)的下界。

对于全部列表，若要把增长常数确定为 $C$，等价于证明 $\log(f(n)/g(n))/\sqrt n\to0$。后续[共享交点的计数](../erdos-733-degree-two/README.md)已证明这个比值的归一化对数下极限严格大于 1，排除了该条件。全体列表的极限存在性仍待证明。[Erdős 原文](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=12) · [相关文献](references.md) · [逐步推导](derivation.md) · [依赖图](PROOF_GRAPH.md)

## 复现

保留原有 #733 上界、构造下界、列表扩张、整数分拆四个案例及其归档。运行时会从中生成 `PriorUpper`、`PriorLower`、`PriorProfile` 和 `PriorGrowth` 四个已核对的 Lean 支持模块。

```sh
P=examples/erdos-733-pencil
R=.math-miner/733-pencil-run
A=.math-miner/733-pencil-export
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner discover "$R" "$P"/proofs
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --order depth
python3 -m math_miner export "$P" "$R" "$A" --leanchecker
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```

## 本次验收

37 个数学节点、36 条声明、12 个任务。其中 12 条声明直接复用此前案例，其他证明项在本例验收。任务均首轮通过。[15 项独立题面](target-spec.lean)和 [6 项附加检查](statement-check.lean)通过。预检与正式验收的 [47 条引用](../../verified/erdos-733-pencil/dependencies.json)和成品摘要一致。

[Lean 成品](../../verified/erdos-733-pencil/Solution.lean) · [验收回执](../../verified/erdos-733-pencil/receipt.json) · [公理审计](../../verified/erdos-733-pencil/axioms.log) · [11 个模块重放](../../verified/erdos-733-pencil/leanchecker-modules.log) · [清单](../../verified/erdos-733-pencil/manifest.json)。这次未运行 Lake Comparator。
