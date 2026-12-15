# 2026-12-15 · 52 · 二重对数下界通过干净副本和空环境重放

[第 48 批](2026-12-15-48-erdos-664-loglog.md)已验收完整设计的二重对数下界。这次检查能否在不复制项目构建产物的情况下，换一种任务顺序复现同一份证明，再从空环境检查它所用的导入。

## 实际验证

1. 只复制 Git 可见的项目文件，按[锁文件](../examples/erdos-664-loglog/sources.lock.json)从本地原始源码恢复几何模块。复用锁定的 Lake 依赖，项目构建复用清单为空，复制字节数为零。9 个支持模块均重新编译。
2. 在新运行目录用两个工作槽按计划顺序完成 23 个任务，15 个目标通过 Math Miner 整案验收。将[成品](../verified/erdos-664-loglog/Solution.lean)、[验收回执](../verified/erdos-664-loglog/receipt.json)和 [61 条直接依赖记录](../verified/erdos-664-loglog/dependencies.json)与原先按依赖深度调度的结果逐字节比较，三份文件完全相同。
3. 执行 `replay-imports`，从空环境重放 Solution 及导入，命令耗时 694.86 秒。逐项核对[报告](../docs/replay-imports-results.json)中成品、回执和本机 Solution.olean 的 SHA-256，均一致。再次运行 `check-archive --run --require-manifest`，33 个本地证明项、文件清单、依赖图和锁定来源检查通过。

## 限制

本次未新增数学目标或更改[原归档](../verified/erdos-664-loglog/manifest.json)。题面核对和传递公理审计在整案验收时执行。空环境重放沿用 Lean 4.30.0 的内核，未运行 Comparator 或其他独立内核。复现步骤和工具链说明见[案例文档](../examples/erdos-664-loglog/README.md)及[复核记录](../docs/replay-imports.md)。

## 归档核对

下表由日志工具离线核对归档后生成。此步骤不运行 Lean。

| 案例 | 任务数 | 验收目标与回执 | 证明 | 文件清单 |
| --- | ---: | ---: | --- | --- |
| [erdos-664-loglog](../examples/erdos-664-loglog/README.md) | 23 | [15](../verified/erdos-664-loglog/receipt.json) | [Lean](../verified/erdos-664-loglog/Solution.lean) | [已核对](../verified/erdos-664-loglog/manifest.json) |

本表共 1 个案例，15 项验收目标。

<!-- math-miner-snapshot-v1 {"docs":"6a7c1962928af81b4d17b6b99404ef62732dfb7e47289f4eb2664cb43c38b109","entries":"2f1924d13234fbfa4575453b1186394f129ecba81aeb65a43533d2e76fa3da3c","examples":"db7fe49f1f5584a99e68356d7302198bf0e97e73a89ab5a73faeee131824bc6e","indexes":"b3a504d10063c164be230de97c30660f3863bad29aceaef9e99238016d055bc8","math_miner":"3887b36f0a2d0436f7838e626dbb93f8f9fd467aa0d8f8addf8ece7864a15f90","root":"8e886f277cdcda9d1906e3cf014b1ab40c23d56527d83385c8b2029c4eb82b28","scripts":"31618f0b44483e760473214ea086341e4ee6ef3940c80a4f0833fb709f1d36cf","tests":"7ba4aa095d73cc5a585eec1137f1218ac35c775d21e9d876388f98a26aa71050","updates":"bf76d9a1ccb07130d838c04ca4b96eea5f68803e8437836f2fa304248e4e855b","verified":"9f9618454f4f07f5dcdc81f4c9a34e3ecef77de6dc123bafce805d3abac2acb0"} -->
