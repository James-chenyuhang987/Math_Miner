# Erdős #733 · 四方向网格迫使任意实现含有大量例外点

[推导](derivation.md) · [证明依赖图](PROOF_GRAPH.md) · [独立题面](target-spec.lean) · [例子](statement-check.lean) · [文献与许可](references.md)

[上一批](../erdos-733-sparse/README.md)证明了有少量例外点实现的列表数的精确增长常数。能否给每个列表都选一个这样的实现？本例给出否定答案。

一条大直线至少含三个配置点。例外点是位于三条或更多大直线上的配置点。对每个 $n\ge49$，有一个 $n$ 点确定的完整列表，**它的每一种实现**都含有超过 $T(n)^2$ 个例外点，其中

$$
T(n)=\left\lfloor\frac{\lfloor\sqrt n\rfloor-1}{3}\right\rfloor,
\qquad \frac{T(n)^2}{n}\longrightarrow\frac19.
$$

记 $H(n,e)$ 为有至多 $e$ 个例外点实现的完整列表数，$f(n)$ 为所有完整列表数。每个 $c<1/9$ 都满足，对充分大的 $n$ 和所有自然数 $e\le cn$，都有 $H(n,e)<f(n)$。特别地，$n\ge6400$ 就有 $H(n,\lfloor n/10\rfloor)<f(n)$。

## 如何从列表排除所有低例外点实现

阈值 $t\ge2$ 为整数。对完整列表 $X$ 计算一个只依赖于列表的量

$$
M(X,t)=\sum_{x\in X}\max(0,x-t).
$$

- 若一次实现里至多 $t^2$ 个点例外，取所有长度大于 $t$ 的直线，设有 $m$ 条。点的度数记为 $d$。两条不同直线至多相交于一点，故 $\sum(d-2)_+^2\le\sum d(d-1)\le m^2$。柯西不等式给出超出两次的关联总数至多 $tm$。于是 $M(X,t)\le2n$。
- 取 $k=\lfloor\sqrt n\rfloor+1$，在网格 $\{(i+2j,j):0\le i,j<k\}$ 中任选 $n$ 个点，$i,j$ 取整数。斜率 $0,1/2,1,1/3$ 的四组平行线分别按 $j,i,i+j,j-i$ 分组。共至多 $6k$ 条线，每个点被覆盖四次。没有成为确定直线的辅助线在截断后贡献为零。因此 $M(X,t)\ge4n-6kt$。
- 对 $n\ge49$，代入 $t=T(n)$ 有 $3kt<n$。网格列表的截断和严格大于 $2n$，任何其他实现都必须保持这一数值。

## 可以手算检查的规模

运行 `python3 examples/erdos-733-grid/check_grid.py`。脚本在小网格上用整数直线方程逐对枚举，按最大公因数和符号规范化，核对所有线贡献的点对数。下表是 $n=49$ 的一份实例。

| 线上点数 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 直线条数 | 452 | 62 | 18 | 4 | 12 | 2 | 6 |

点对数合计为 $1176=\binom{49}{2}$。$t=2$ 时截断和为 $204>98$。表格来自独立枚举，Lean 的一般定理对网格中每个 49 点子集都成立。

## 对极限问题的影响

令 $B(n,e)=f(n)-H(n,e)$。计数时，只有所有实现都超过上限的列表才计入 $B$。任取 $e(n)=o(n)$，$B(n,e(n))$ 最终为正，且

$$
\frac{\log f(n)}{\sqrt n}-
\max\left(\frac{2\pi}{\sqrt3},\frac{\log B(n,e(n))}{\sqrt n}\right)
\longrightarrow 0.
$$

这给出对任意候选极限的等价判据。网格证明确实有遗漏列表。它没有估计这类列表占全部列表的比例，也没有给出全体列表的极限值。

## 验收与复现

20 个任务首轮通过，17 个目标与[独立题面](target-spec.lean)一致，48 条声明的 [56 条实际依赖](../../verified/erdos-733-grid/dependencies.json)与预检一致。Lean 4.30.0 的内核和传递公理检查通过，15 个项目模块经 leanchecker 逐模块重放。未运行 Comparator 或本案例的空环境重放。

[Lean 成品](../../verified/erdos-733-grid/Solution.lean) · [回执](../../verified/erdos-733-grid/receipt.json) · [清单](../../verified/erdos-733-grid/manifest.json)

从仓库根目录运行，选取新的运行目录。

```sh
P=examples/erdos-733-grid
R=.math-miner/grid-reproduction
A=verified/erdos-733-grid
python3 -m math_miner check-archive "$P" "$A" --require-manifest
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --order depth
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```
