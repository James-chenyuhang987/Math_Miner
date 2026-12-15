# Erdős #733 · 全直线列表的精确扩张与子列极限

令 $f(n)$ 为平面上 $n$ 点确定的**全部不同直线**的大小列表种数，$a_n=\log f(n)/\sqrt n$。[Erdős 在公式 (2) 后](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=12)进一步问 $a_n$ 是否收敛，若收敛，极限是多少。

## 可以把问题缩小到平方数

对任意严格递增的自然数列 $s_i$，只要 $s_{i+1}/s_i\to1$，就有

$$
a_n\to c \quad\Longleftrightarrow\quad a_{s_i}\to c.
$$

进一步，抽样后仍能找到原来所有的子列极限，这些极限恰好组成非空闭区间

$$
[\liminf a_n,\limsup a_n],\qquad
\sqrt2\log 4\le\liminf a_n\le\limsup a_n<\infty.
$$

例如取 $s_i=i^2$ 或 $i^3$，甚至任一固定正整数次幂都成立。这个结论没有给出平方数上的收敛性。**区间是否退化为一点仍未证明。**

[共点直线列表的后续案例](../erdos-733-pencil/README.md)证明这一子族在 $n+1$ 个点上恰有 $p(n)$ 种列表，从而得到全直线计数的下界常数 $\pi\sqrt{2/3}$。

## 数学主线

**由点对恢复列表。** 令 $w(k)=k(k-1)$。每个有序异点对恰好属于一条确定直线，因此 $\sum_{k\in X}w(k)=w(n)$，这里按重数求和。给定 $n$ 和去掉所有 2 后的多重集 $M$，原列表中 2 的个数恰为

$$
\frac{w(n)-\sum_{k\in M}w(k)}2.
$$

例如三点不共线时，$M$ 为空，完整列表有三个 2。若允许任选直线，$[2,2]$ 同样可能出现，所以这个恢复公式只适用于全直线版本。关于版本的定义见[来源说明](references.md)。

**精确扩张。** [前一案例](../erdos-733-lower/README.md)可在旧点集之外逐个加入新点，同时不改变 $M$。点数由 $n$ 增至 $m$ 时，列表恰好补入 $\binom m2-\binom n2$ 个 2。故 $f(n)$ 单调非降。若 $m>n$ 且 $m\ge3$，将所有点排成一条直线可产生全新的多重集 $\{m\}$，故严格增长。另有 $f(n)=1$ 当且仅当 $n\le2$。

**控制下降幅度。** 对 $0<u\le n\le m\le v$，由分子单调性可得 $a_n\le a_m\sqrt{v/u}$。结合[全局上界](../erdos-733/README.md)，在相邻两个抽样点之间，较早项超出较晚项的幅度趋于零。若两端抽样值都趋于 $c$，中间的值也被夹到 $c$ 附近。这里不需要假定 $a_n$ 本身单调。

**取遍中间极限。** 取上下极限之间的 $x$。在全序列上找任意晚的高值和低值，分别向右、向左传给抽样点。若抽样列最终跳过 $x$ 的某个邻域，上述下降幅度的限制使它一旦进入高侧就无法再回到低侧。这与低值反复出现矛盾。端点同样适用。

[完整推导](derivation.md) · [证明依赖图](PROOF_GRAPH.md) · [独立题面](target-spec.lean) · [附加例子](statement-check.lean)

## 复现

在项目根目录保留 `erdos-733` 和 `erdos-733-lower` 两个案例及验收归档。复用既有可信下界运行时可在 `prepare` 命令附加 `--reuse-build` 与该运行目录的路径。

```sh
P=examples/erdos-733-profile
R=.math-miner/733-profile-run
A=.math-miner/733-profile-export
python3 -m math_miner plan "$P"
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner discover "$R" "$P"/proofs
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --keep-going
python3 -m math_miner export "$P" "$R" "$A" --leanchecker
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```

## 本次验收

37 个数学节点、37 条声明、15 个任务。[16 项独立题面](../../verified/erdos-733-profile/receipt.json)以及 6 项附加例子通过。所有任务首轮通过，`discover` 与最终验收提取的 [52 条引用](../../verified/erdos-733-profile/dependencies.json)一致。

[完整证明](../../verified/erdos-733-profile/Solution.lean) · [公理审计](../../verified/erdos-733-profile/axioms.log) · [9 个模块重放](../../verified/erdos-733-profile/leanchecker-modules.log) · [清单](../../verified/erdos-733-profile/manifest.json)。本次未运行 Lake Comparator。
