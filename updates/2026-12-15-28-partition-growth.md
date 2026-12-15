# 2026-12-15 · 28 · Erdős 1942 年整数分拆的对数渐近

[第 23 批](2026-12-15-23-erdos-733-lower.md)把全直线列表计数与整数分拆数联系起来。本批先将分拆增长做成可独立复用的案例，以便后续导入几何证明。[项目说明](../examples/partition-growth/README.md) · [依赖图](../examples/partition-growth/PROOF_GRAPH.md)

## 原文校对

[Erdős 1942 年原论文](https://www.renyi.hu/~p_erdos/1942-02.pdf#page=1)第 437 页的公式 (2) 旁将 $p(0)$ 印作 0。按此取值，代入 $n=1$ 会推出 $p(1)=0$。本例以正整数多重集为定义，证明零有且只有一个空分拆。负指标对应的项由显式不等式排除。[扫描件与校对细节](../examples/partition-growth/references.md)

## 补齐下界

删除与放回指定部件给出递推式。除以候选的指数增长项后，利用几何级数一阶矩和 Basel 求和得到严格上界。第 438 页略去的下界用有限部分和加指数尾估计处理，最后沿递推强归纳。严格上下界合成 $\log p(n)/\sqrt n\to\pi\sqrt{2/3}$。[详细推导](../examples/partition-growth/derivation.md)

## 验收

- 先在 Lean 4.30.0 单文件检查中核对[独立题面](../examples/partition-growth/target-spec.lean)与 [6 个附加例子](../examples/partition-growth/statement-check.lean)，包括初值及恰好用空分拆的边界项。
- Math Miner 使用长链优先双并发重放。40 个数学节点、44 条 Lean 声明、26 个任务，任务均首轮通过。预检与最终的源码摘要、[66 条引用](../verified/partition-growth/dependencies.json)一致。目标通过[三公理审计](../verified/partition-growth/axioms.log)，[4 个模块](../verified/partition-growth/leanchecker-modules.log)由 leanchecker 重放。
- 本批验证公式 (2)–(5) 的对数主项，未证明更精确的分拆数首项乘法常数，未运行 Lake Comparator。

## 归档核对

下表由日志工具离线核对归档后生成。此步骤不运行 Lean。

| 案例 | 任务数 | 验收目标与回执 | 证明 | 文件清单 |
| --- | ---: | ---: | --- | --- |
| [partition-growth](../examples/partition-growth/README.md) | 26 | [10](../verified/partition-growth/receipt.json) | [Lean](../verified/partition-growth/Solution.lean) | [已核对](../verified/partition-growth/manifest.json) |

本表共 1 个案例，10 项验收目标。
