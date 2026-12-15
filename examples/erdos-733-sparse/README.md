# Erdős #733 · 允许少量点经过三条以上大直线

[数学推导](derivation.md) · [依赖图](PROOF_GRAPH.md) · [独立题面](target-spec.lean) · [例子](statement-check.lean) · [参考资料](references.md) · [验收回执](../../verified/erdos-733-sparse/receipt.json)

对 $n$ 个不同平面点，取它们确定的**全部**直线，按线上点数从小到大排序并保留重数。令 $f(n)$ 表示可能得到的不同列表数。至少含三个配置点的直线称为大直线。一个配置点若在三条或更多大直线上，就称为例外点。

记 $H(n,e)$ 为**至少有一种实现**只用至多 $e$ 个例外点的列表数。同一列表的其他实现可以有更多例外点。于是 $H(n,0)$ 等于[每点至多属于两条大直线的列表数](../erdos-733-degree-two/README.md)，$H(n,n)=f(n)$。

## 已证明的增长常数

任取自然数值函数 $e(n)$，只要 $e(n)/n\to0$，就有

$$
\lim_{n\to\infty}\frac{\log H(n,e(n))}{\sqrt n}
=K=\frac{2\pi}{\sqrt3}.
$$

例如每次允许 27 个例外点，或随规模允许 $\lfloor\sqrt n\rfloor$ 个，结果都一样。这个结论控制的是**列表的种数**。[后续的网格案例](../erdos-733-grid/README.md)证明，任意次线性上限最终都会漏掉一些列表。

## 编码为何有效

固定整数 $d\ge1$。一条大直线长 $x$，其中有 $r$ 个例外点、$s=x-r$ 个普通点。

1. 若 $d(x-1)\le(d+1)s$，存下 $x-1$。普通点至多计入两次，故这些部件之和至多 $R=2n+\lfloor2n/d\rfloor$。每个部件至少为 2，可以补 1 形成 $R$ 的分拆，并在解码时无损去掉 1。
2. 剩余直线满足 $r\ge2$ 且 $x\le(d+1)r$。对例外点集应用[富点直线界](../erdos-733/README.md)，控制原始长度落在每个二进区间的直线数。这里按原始长度编码，保留了普通点和例外点的合计。
3. 合并两类，再用[点对数](../erdos-733-profile/README.md)恢复所有长度为 2 的直线。若两份编码相同，完整列表也相同。

令 $p$ 为整数分拆数，$A=2304(d+1)^3$，$D(A)$ 在[题面](target-spec.lean)中显式给出。上述编码证明

$$
H(n,e)\le p(R)\exp\!\big(D(A)\sqrt e\big).
$$

固定 $d$ 时，第二项对归一化对数的贡献趋于零。利用[分拆渐近式](../partition-growth/README.md)后再令 $d$ 增大，得到上界 $K$。下界由零例外点子族给出。

## 全部列表的等价条件

设 $a(n)=\log f(n)/\sqrt n$。Lean 证明了 $a(n)$ **不趋于** $K$ 当且仅当存在固定 $\delta,c>0$，使无穷多个 $n$ 满足

$$
\frac{H(n,\lfloor\delta n\rfloor)}{f(n)}<\exp(-c\sqrt n).
$$

因此，若要使全部列表的增长超出这个常数，仅找出某个需要很多例外点的列表还不够。需要证明在某些越来越大的规模下，有少量例外点实现的列表所占比例按上述速度衰减。全体极限是否存在及其值仍未确定。

## 验收与复现

Lean 4.30.0。54 个数学节点，53 条声明，其中复用 13 条，20 个任务首轮通过。[62 条实际依赖](../../verified/erdos-733-sparse/dependencies.json)与预检一致。15 个独立目标及 8 个例子通过检查。项目的 14 个模块由 leanchecker 逐模块重放。未运行 Comparator 或空环境导入重放。

从仓库根目录运行，使用新的运行目录。第一步只依赖本地归档，不执行 Lean。

```sh
P=examples/erdos-733-sparse
R=.math-miner/sparse-reproduction
A=verified/erdos-733-sparse
python3 -m math_miner check-archive "$P" "$A" --require-manifest
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --order depth
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```
