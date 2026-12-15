# 2026-12-15 · 31 · 两份分拆的配对编码与受限列表的精确增长常数

[案例说明](../examples/erdos-733-degree-two/README.md) · [推导](../examples/erdos-733-degree-two/derivation.md) · [依赖图](../examples/erdos-733-degree-two/PROOF_GRAPH.md) · [参考资料](../examples/erdos-733-degree-two/references.md)

## 结论和原问题的距离

取 [Erdős 原文](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=12)中的全部确定直线列表。令 $h(n)$ 计数存在某种实现使每个配置点至多属于两条大直线的列表，$f(n)$ 计数全部列表。这里大直线至少含三个点。已证明

$$
\lim_{n\to\infty}\frac{\log h(n)}{\sqrt n}
=\frac{2\pi}{\sqrt3}
\le\liminf_{n\to\infty}\frac{\log f(n)}{\sqrt n}.
$$

[第 29 批](2026-12-15-29-erdos-733-pencil.md)提出以共点列表数 $p(n-1)$ 为基准的比值判据。本批证明 $\log(f(n)/p(n-1))/\sqrt n$ 的下极限严格大于 1，排除了全体列表也以共点常数增长的可能。**全体列表极限是否存在、下界是否最优仍待证明。**

## 配对编码

- 对 $N=m^6$ 的每份分拆取最大正方形。右侧列高与下方行长分别用偶数、奇数标签保存。固定边长、小标签重数和每隔 $m$ 个单位的高度，同组的有序对可以用[第 30 批交点构造](2026-12-15-30-erdos-733-crossings.md)实现。主线、副线的大小范围分离，所以可以解码。
- 记 $L(m)=(2m^6+1)^{3m^2+2}$。当 $m\ge1$ 且 $n\ge 2m^6+40m^5$ 时有 $p(m^6)^2\le L(m)^2 h(n)$。分组的对数损失除以 $m^3$ 趋于零。利用[第 28 批分拆渐近](2026-12-15-28-partition-growth.md)和 $h(n)\le p(2n)$ 完成夹逼。
- [235 点实例](../examples/erdos-733-degree-two/Example235.lean)选取两份不同的 64 的分拆，得到 13 条主线和 9 条副线。该文件在已验收 Solution 上单独编译通过，未计入下列 18 个目标。

## 验证

[18 项独立题面](../examples/erdos-733-degree-two/target-spec.lean)和 [8 个例子](../examples/erdos-733-degree-two/statement-check.lean)通过。整案 70 个数学节点、69 条声明、24 个任务。复用 8 个模块的构建，全部任务首轮成功。候选预检和最终验收的 [92 条实际依赖](../verified/erdos-733-degree-two/dependencies.json)与证明摘要一致。所有目标的[公理依赖](../verified/erdos-733-degree-two/axioms.log)均在标准三公理内。[13 个模块](../verified/erdos-733-degree-two/leanchecker-modules.log)经 leanchecker 重放，清单与归档核对、3 项归档测试通过。未运行 Lake Comparator。

## 归档核对

下表由日志工具离线核对归档后生成。此步骤不运行 Lean。

| 案例 | 任务数 | 验收目标与回执 | 证明 | 文件清单 |
| --- | ---: | ---: | --- | --- |
| [erdos-733-degree-two](../examples/erdos-733-degree-two/README.md) | 24 | [18](../verified/erdos-733-degree-two/receipt.json) | [Lean](../verified/erdos-733-degree-two/Solution.lean) | [已核对](../verified/erdos-733-degree-two/manifest.json) |

本表共 1 个案例，18 项验收目标。
