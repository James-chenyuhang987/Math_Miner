# 2026-12-12 · 03 · #733 与 #664 案例验收

## 新论文录入

用 `init` 建立 #733 的数学草稿，依据 Szemerédi–Trotter 定理 2 和定理 4 将上界拆成 5 个节点。未配置 Lean 时，`plan` 列出了 3 个待审节点，`graph` 生成了可追踪到原文的依赖图。原文行号之外的印刷页码保存在中文摘记里。 [#733 证明图](../examples/erdos-733/draft/PROOF_GRAPH.md) · [Szemerédi–Trotter 原论文](https://trotter.math.gatech.edu/papers/38.pdf#page=10)

## 数学路线修订

- #664 固定常数版本重新验收了 8 个任务。最终回执中，目标题面对齐、独立陈述检查与内核及公理审计均通过。
- 另建对数下界草稿，增加较强的好样本引理与 Alon 定理 2.1 的显式对数下界目标。两份新签名随原有目标签名一起通过准备阶段检查，原有 8 个任务经 `carry` 全部复验。
- 新增的取样引理仍有缺口，需要补随 $n$ 增长的击中集大小范围的并集界，以及更强的点度下尾界。新引理及对数下界任务显示为阻塞，整案验收没有生成成功回执。
- #664 的最终任务首页由 265 行缩到 42 行，完整参考信息保存在 `context.md`。这个度量针对任务包首页，Lean 仍会重检该任务所需的上游证明。

## 验收记录

- 固定常数回执位于 `.math-miner/erdos-664-product-check/verification-lean-kernel-and-axiom-audit.json`。
- 对数下界草案的迁移报告位于 `.math-miner/erdos-664-log-draft/carry-report.json`。
- 最终运行 8 项回归测试，全部通过。#733 仍处于数学蓝图阶段，#664 的显式对数下界仍处于草稿阶段。Comparator 本次未运行。
