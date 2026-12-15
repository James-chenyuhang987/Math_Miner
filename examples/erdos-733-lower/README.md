# Erdős #733 · 全直线计数的构造下界与双边估计

给定平面上的 $n$ 个点，列出每条由两个点确定的直线所含的点数。每条直线只计一次，大小相同的不同直线在列表中保留重数。按非降顺序排列，令 $f(n)$ 为所有点集能产生的不同列表数，$d(n)$ 为允许任选部分直线时的列表数。

[Erdős 原文第 12 页公式 (2)](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=12)使用 $f(n)$。[此前的上界](../erdos-733/README.md)直接针对 $d(n)$。三点不共线时，原文版本必须记录 $[2,2,2]$，选线版本还允许 $[2,2]$、$[2]$ 和空列表。因此可以沿 $f(n)\le d(n)$ 传递上界，证明下界则需要构造完整列表。

## 结果

对 $n\ge25$，有

$$
\log f(n)>\sqrt{2}\log(4)\sqrt n-4\log(4)-\log n.
$$

因此存在 $C>0$，对任意 $c<\sqrt{2}\log 4$，充分大的 $n$ 满足

$$
\exp(c\sqrt n)<f(n)\le d(n)<\exp(C\sqrt n).
$$

这给出原文公式 (2) 和可选线版本的严格双边估计。归一化量 $a_n=\log f(n)/\sqrt n$ 的下极限至少为 $\sqrt 2\log 4$，上极限有限。是否存在极限及其具体数值仍未得到证明。下界常数来自下面的构造，未断言最优。

后续的[精确扩张与子列极限](../erdos-733-profile/README.md)证明了这两个极限之间的每个数都能作为子列极限，取平方数抽样后仍然如此。

[共点直线列表的后续案例](../erdos-733-pencil/README.md)证明这一子族在 $n+1$ 个点上恰有 $p(n)$ 种列表，从而得到全直线计数的下界常数 $\pi\sqrt{2/3}$。

## 如何构造并计数

1. **控制所有三点及以上的直线。** 给定一个多重集，每项至少为 3，总和不超过 $n$。先补若干个无三点共线的点。每处理一项 $k$，取一条没有旧点的水平线，沿它逐个加入 $k$ 个点。每次避开旧点以及旧点对确定的其他直线。每条其他直线最多排除一个位置。在加入下一点前，按当前点集重新计算需要避开的直线。
2. **恢复重数。** 最终在每条指定直线上恰有相应个数的点，其他直线最多经过两个点。从完整列表删去所有 2 就能恢复原多重集。例如 $n=8$ 时可恢复 $\{4,4\}$，两条直线都被保留。
3. **互补计数。** 从 $0,\ldots,s$ 中取一个含 $r$ 项的多重集，计有 $\binom{s+r}{r}$ 种。将每项 $i$ 分别改成 $i+3$ 和 $s-i+3$，两种编码的总费用相加恰为 $r(s+6)$。若它至多为 $2n$，至少一种编码可实现。只需多记一个二值标签就能逆推原多重集。因此 $\binom{s+r}{r}\le 2f(n)$。
4. **优化参数。** 取 $s=r=\lfloor\sqrt{2n}\rfloor-3$。当 $n\ge25$ 时有 $r\ge4$ 且 $2r\le n$。结合 $4^r<r\binom{2r}{r}$，得到上述对数下界。
5. **另一条有限估计。** 记 $p(n)$ 为整数分拆数。删去分拆中的 1 和 2，保留其余多重集与 2 的个数，由总和恢复 1 的个数。因此 $p(n)\le(\lfloor n/2\rfloor+1)f(n)$。指数下界证明不依赖分拆渐近公式。

[逐步推导](derivation.md) · [证明依赖图](PROOF_GRAPH.md) · [参考与许可](references.md) · [独立题面](target-spec.lean) · [边界与重数检查](statement-check.lean)

## 复现

从仓库根目录运行。需要保留同级的 [erdos-733](../erdos-733/README.md) 案例与其[已验收证明](../../verified/erdos-733/Solution.lean)。本例通过 `PriorUpper` 引用这份归档的两条声明及其依赖。已有相同工具链、相同 Mathlib 的可信本地工程时，可在 `prepare` 后附加 `--reuse-dependencies` 和该工程的路径。

```sh
P=examples/erdos-733-lower
R=.math-miner/733-lower-run
A=.math-miner/733-lower-export
python3 -m math_miner plan "$P"
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner discover "$R" "$P"/proofs
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --keep-going
python3 -m math_miner export "$P" "$R" "$A" --leanchecker
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```

## 本次验收

[11 个目标](../../verified/erdos-733-lower/receipt.json)全部通过独立题面和 Lean 内核审计。32 个数学节点，34 条声明，17 个任务。所有任务首轮通过。`discover` 提取的 44 条引用与[正式依赖](../../verified/erdos-733-lower/dependencies.json)完全一致。另运行 5 个补充例子，检查空集、单点、三点、大小重复和中心二项式系数的数值下界。

[最终证明](../../verified/erdos-733-lower/Solution.lean) · [公理审计](../../verified/erdos-733-lower/axioms.log) · [8 个模块重放](../../verified/erdos-733-lower/leanchecker-modules.log) · [归档清单](../../verified/erdos-733-lower/manifest.json)。本次没有运行 Lake Comparator。
