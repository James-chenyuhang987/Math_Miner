# 2026-12-15 · 45 · 相交集合的击中概率上界

[第 43 批](2026-12-15-43-erdos-664-block-design.md)先筛选互不相交的直线交集，舍弃了大量可用的直线。为利用这些信息，本批参考 [Janson 不等式的依赖关系](https://yufeizhao.com/pm/8.pdf#page=1)，独立证明一个适合公平抽样的充分条件。

## 怎样控制相关性

每个集合 S 对漏选它的样本赋权 p·2^|S|，其余样本赋零。权重都不超过 1，且对每个 S，所有与它相交的其他集合 T 满足 Σ p·2^|S∩T|≤1/2 时，击中全部 M 个集合的样本比例至多为 (1−p/2)^M，进而至多为 exp(−pM/2)。[逐步推导](../examples/cube-hitting/derivation.md)解释了怎样按邻居拆乘积，再用并集大小计算相关项。[三点例子](../examples/cube-hitting/README.md)验证了把相交集合当作独立集合会低估击中概率。

## 实际验证

- 草稿分模块编译，再合成单文件追踪。18 条声明、23 条直接依赖，所有声明均可从目标到达。
- 整案用 Lean 4.30.0 复用固定的 Mathlib 依赖。12 个任务首轮通过，[7 项独立题面](../examples/cube-hitting/target-spec.lean)和 [6 个补充例子](../examples/cube-hitting/statement-check.lean)通过。严格依赖图与草稿一致，传递公理核对通过。
- 导出时逐模块重放 4 个项目模块。运行、回执、文件清单经 `check-archive --run --require-manifest` 核对一致。

## 限制

目前只处理有限个独立公平位和局部条件，未证明一般形式的 Janson 不等式。尚须补齐容器估计、射影平面上的邻居数和参数选择，才能将这一界用于 Nie 定理 1.2。未运行 Comparator。

## 归档核对

下表由日志工具离线核对归档后生成。此步骤不运行 Lean。

| 案例 | 任务数 | 验收目标与回执 | 证明 | 文件清单 |
| --- | ---: | ---: | --- | --- |
| [cube-hitting](../examples/cube-hitting/README.md) | 12 | [7](../verified/cube-hitting/receipt.json) | [Lean](../verified/cube-hitting/Solution.lean) | [已核对](../verified/cube-hitting/manifest.json) |

本表共 1 个案例，7 项验收目标。

<!-- math-miner-snapshot-v1 {"docs":"d2b0b6b9bbad242baa3b83b8b3972e75e1e848153ab06ec0a7ddf2fee9f46274","examples":"4021865e661942e0c35f82582538cca394dba17401ecd1eac685c3167c865ac4","indexes":"a26125695b320a701131054e496fde958b0b3294674fff9c8267a4f92cdf2b06","math_miner":"3887b36f0a2d0436f7838e626dbb93f8f9fd467aa0d8f8addf8ece7864a15f90","root":"9e0f5080186a7c6e58e292ce91ab5546eb17267367d3faa0200e5bfbb721fe38","scripts":"e5d061e7df28822490162c238e67a6f3300c9324165a7d05596f74b1cfdf13ce","tests":"7d21a413a05e90a5de1d8e0c0b1fff65f9921bbb1493ed0b4272e33a32c12bb4","updates":"e263a6d2a4163ad917628a10bc32a82aa9e00c3d80157dccc861226a58cecdf5","verified":"9fcc82509d578853d7fae0d8ca8b782df37dbdef69a1041e520d92ceb70e70ee"} -->
