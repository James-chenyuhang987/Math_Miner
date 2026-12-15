# Erdős #733 · 共享交点带来的增长常数

设 $f(n)$ 是平面上 $n$ 个点确定的全部不同直线的点数列表种数。列表非降，保留重复大小。至少含三个点的直线称为大直线。记 $h(n)$ 为至少有一种实现满足**每个配置点至多属于两条大直线**的列表数。

## 结论

$$
\lim_{n\to\infty}\frac{\log h(n)}{\sqrt n}
=\frac{2\pi}{\sqrt{3}}
\le \liminf_{n\to\infty}\frac{\log f(n)}{\sqrt n}.
$$

右边仍是下极限。尚未证明全体列表有极限，也未证明这个下界最优。

[共点子族](../erdos-733-pencil/README.md)的计数为 $p(n-1)$，其中 $p$ 是整数分拆数。上式的常数约为 3.628，比共点子族的 $\pi\sqrt{2/3}$ 高约 1.063。Lean 独立核对了

$$
\liminf_{n\to\infty}
\frac{\log(f(n)/p(n-1))}{\sqrt n}
\;\ge\;\frac{2\pi}{\sqrt 3}-\pi\sqrt{2/3}>1.
$$

因此共点子族给出的常数不可能是全体列表的极限。这里比较的是列表种数。一个列表可以有多种实现。

## 两份分拆怎样放进同一个列表

[交点构造](../erdos-733-crossings/README.md)已给出 $h(n)\le p(2n)$。下界的难点是用接近 $2N$ 个点，编码接近 $p(N)^2$ 份有序对。

**先去掉最大正方形。** 把 $N=m^6$ 的分拆画成左对齐的方格图。取边长为 $k$ 的最大正方形。右侧的每个列高 $j$ 写成偶数 $2j$，下方的每个行长 $j$ 写成奇数 $2j-1$。右侧补零到 $N$ 列。知道 $k$ 和标签多重集就可还原原分拆。

例如 $(6,4,3,2,1)$ 的正方形边长为 3。右侧行长为 $3,1,0$，三个非空列的高度为 $2,1,1$。下方行长为 $2,1$。非零标签为 $4,2,2,3,1$。

**把少量信息固定下来。** 记录 $k$、每个小于 $m^2$ 的标签的重数，以及其余标签在 $0,m,2m,\ldots,2m^3$ 各个阈值以上的数量。记录总数至多为

$$
L(m)=(2m^6+1)^{3m^2+2}.
$$

因此至少有一组分拆共享这些记录，组内大小至少为 $p(m^6)/L(m)$。

**任取同组有序对。** 第一份的大标签记为 $A$，第二份的大标签各减 $m$ 得 $B$。对任意 $i$，区间 $[i,i+m]$ 中总有一个 $m$ 的倍数。由高度单调性，$B$ 中大于 $i$ 的项数不超过 $A$ 中大于 $i$ 的项数。大于所有标签的阈值直接给出零。于是满足交点构造的条件。

取 $2k+3$ 条主线，副线的基础大小取 $m+3$。副线大小至多 $2k+3$，主线大小至少 $2k+5$。从完整列表中删掉二点线，按这个间隔区分主副线，就能解码两份输入。分组时固定的信息在同一组内共享，不必向点集中额外写入。

## 一个可逐项检查的例子

取 $m=2$。下面的两份分拆都有 64 格，最大正方形边长都是 5，两行记录同属一组。

| 分拆 | 非零标签 |
| --- | --- |
| $(9,9,9,7,5,5,5,5,5,5)$ | $(6,6,8,8,9,9,9,9,9)$ |
| $(9,9,9,9,9,5,4,4,3,3)$ | $(5,5,7,7,9,10,10,10,10)$ |

它们各有 60 个零标签。在阈值 $0,2,4,6,8,10$ 处，大标签的高度均为 $9,9,9,7,5,0$。把第一行用于主线、第二行用于副线，构造只需 $78+39+73+45=235$ 个点。

- 13 条主线的大小为 24 六次、22 两次、20 一次和 15 四次。
- 9 条副线的大小为 8 两次、10 两次、12 一次和 13 四次。

[这个例子的 Lean 文件](Example235.lean)在已验收的 Solution 上单独编译。它验证了编码、同组条件、实际费用、主副线以及列表的存在性。它独立于整案的 18 项题面。

## 费用与极限

大标签个数至多 $2m^4$。第一份大标签之和加上 $2k^2$ 至多为 $2m^6$。据此可把构造的总点数控制在

$$
B(m)=2m^6+40m^5.
$$

Lean 证明了对每个 $m\ge1$ 和每个 $n\ge B(m)$ 都有

$$p(m^6)^2\le L(m)^2 h(n).$$

这里的 40 是方便估计的常数。由于 $\log L(m)/m^3\to0$，且 $\sqrt{B(m+1)}/m^3\to\sqrt 2$，在 $B(m)\le n<B(m+1)$ 上结合[分拆渐近式](../partition-growth/README.md)，得到与上界相同的增长常数。

[参考资料与结论边界](references.md) · [逐条推导](derivation.md) · [依赖图](PROOF_GRAPH.md) · [独立题面](target-spec.lean) · [例子](statement-check.lean)

## 复现

保留同一仓库的上游案例及验收目录。在项目根目录执行以下命令，运行与导出各用一个新目录。已有可信交点案例运行时，可以在 prepare 命令末尾附加 `--reuse-build` 与其路径。

```sh
P=examples/erdos-733-degree-two
R=.math-miner/degree-two-run
A=.math-miner/degree-two-export
python3 -m math_miner plan "$P"
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner discover "$R" "$P"/proofs
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --order depth --keep-going
python3 -m math_miner export "$P" "$R" "$A" --leanchecker
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
EXAMPLE="$PWD/$P/Example235.lean"
(cd "$R/lean" && lake env lean -DwarningAsError=true "$EXAMPLE")
```

## 实际验收

70 个数学节点、69 条声明、24 个任务。[验收回执](../../verified/erdos-733-degree-two/receipt.json)包含 18 项独立题面，另有 8 项附加例子。全部任务首轮通过，92 条[实际依赖](../../verified/erdos-733-degree-two/dependencies.json)与候选预检一致。

[完整证明](../../verified/erdos-733-degree-two/Solution.lean) · [公理审计](../../verified/erdos-733-degree-two/axioms.log) · [13 个模块重放](../../verified/erdos-733-degree-two/leanchecker-modules.log) · [文件清单](../../verified/erdos-733-degree-two/manifest.json)。本次未运行 Lake Comparator。
