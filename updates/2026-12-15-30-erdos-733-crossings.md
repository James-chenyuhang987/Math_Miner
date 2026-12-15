# 2026-12-15 · 30 · 共享交点的几何构造与受限列表上界

[案例说明](../examples/erdos-733-crossings/README.md) · [逐步推导](../examples/erdos-733-crossings/derivation.md) · [依赖图](../examples/erdos-733-crossings/PROOF_GRAPH.md) · [来源](../examples/erdos-733-crossings/references.md)

## 从共点到两两相交

[第 29 批](2026-12-15-29-erdos-733-pencil.md)证明有共点见证的列表恰有 $p(n-1)$ 种。现在每个新交点可以给两条不同的线各贡献一个点。将含至少三个点的直线称为大直线。先选斜率避开旧点对，再选截距避开旧点和所有旧确定直线的交点。新直线可与每条旧大直线共享一个新点，且没有额外的大直线。

在 $m+12$ 个点上可产生大小为 $5,5,m+5$ 的三条大直线。若让它们通过同一配置点，至少要用 $m+13$ 个点。因此 $n\ge12$ 时，全部确定直线列表数 $f(n)$ 严格大于 $p(n-1)$。

## 哪个上界适用

若某一实现中每点至多属于两条大直线，则大直线大小之和至多为 $2n$。补入 1 得到分拆，再用[点对恢复公式](2026-12-15-25-erdos-733-profile.md)恢复二点线重数。这个子族的列表数 $h(n)$ 至多为 $p(2n)$。本批未证明 $h(n)$ 的渐近下界，也未确定全部列表的极限。

## 实际检查

- Lean 单文件通过，[12 项独立题面](../examples/erdos-733-crossings/target-spec.lean)与 [6 个附加例子](../examples/erdos-733-crossings/statement-check.lean)均通过。
- Math Miner 使用 7 个已有构建模块，验证 43 个数学节点、42 条声明、16 个任务。任务均首轮通过，候选证明与交付证明摘要相同，[51 条实际引用](../verified/erdos-733-crossings/dependencies.json)和预检一致。
- [公理审计](../verified/erdos-733-crossings/axioms.log)只列标准三公理。[12 个模块](../verified/erdos-733-crossings/leanchecker-modules.log)经 leanchecker 重放。未运行 Lake Comparator。离线核对和 3 项归档测试通过。

## 归档核对

下表由日志工具离线核对归档后生成。此步骤不运行 Lean。

| 案例 | 任务数 | 验收目标与回执 | 证明 | 文件清单 |
| --- | ---: | ---: | --- | --- |
| [erdos-733-crossings](../examples/erdos-733-crossings/README.md) | 16 | [12](../verified/erdos-733-crossings/receipt.json) | [Lean](../verified/erdos-733-crossings/Solution.lean) | [已核对](../verified/erdos-733-crossings/manifest.json) |

本表共 1 个案例，12 项验收目标。
