# 2026-12-15 · 44 · 完整设计案例通过空环境导入重放

[第 43 批](2026-12-15-43-erdos-664-block-design.md)对完整设计反例做了整案验收和五个项目模块的逐模块重放。其中，几何和容器引理来自锁定的外部 Lean 源码。此次追加[空环境重放](../docs/replay-imports.md)，把 Solution 导入的声明也纳入重放范围。

## 实际验证

`replay-imports` 在原运行目录执行 `leanchecker --fresh Solution`，命令连同前后检查耗时 678.15 秒，通过。将[运行报告](../docs/replay-imports-results.json)中的三项 SHA-256 与[成品](../verified/erdos-664-block-design/Solution.lean)、[回执](../verified/erdos-664-block-design/receipt.json)和本机 Solution.olean 逐项核对，均一致。再次运行 `check-archive --run --require-manifest`，29 个任务、46 个本地证明项、两份依赖图及清单一致，锁定来源齐全。

## 限制

未另开目录重编译项目。沿用 Lean 4.30.0 的内核，未运行 Comparator。独立题面仍由先前的整案流程核对。未改动[原始归档](../verified/erdos-664-block-design/manifest.json)，未新增数学目标。详见[案例说明](../examples/erdos-664-block-design/README.md)。

## 归档核对

下表由日志工具离线核对归档后生成。此步骤不运行 Lean。

| 案例 | 任务数 | 验收目标与回执 | 证明 | 文件清单 |
| --- | ---: | ---: | --- | --- |
| [erdos-664-block-design](../examples/erdos-664-block-design/README.md) | 29 | [16](../verified/erdos-664-block-design/receipt.json) | [Lean](../verified/erdos-664-block-design/Solution.lean) | [已核对](../verified/erdos-664-block-design/manifest.json) |

本表共 1 个案例，16 项验收目标。

<!-- math-miner-snapshot-v1 {"docs":"d2b0b6b9bbad242baa3b83b8b3972e75e1e848153ab06ec0a7ddf2fee9f46274","examples":"997ffc6aa499096aeb87f220fb71aa279aeb765b903aa881564c3074945f4683","indexes":"8fb9c70c207f16779029487861803b662150cbcc64ed2db35be8a1b0c86c6b61","math_miner":"3887b36f0a2d0436f7838e626dbb93f8f9fd467aa0d8f8addf8ece7864a15f90","root":"30d50c69353ab73ac8fdd75c37fd2e39e6f2a1d33944599d79efebf7886eb029","scripts":"e5d061e7df28822490162c238e67a6f3300c9324165a7d05596f74b1cfdf13ce","tests":"7d21a413a05e90a5de1d8e0c0b1fff65f9921bbb1493ed0b4272e33a32c12bb4","updates":"8de54cceac2b17c19ec0b57d5dd7250cfbd09e7cad3d137d17aa19330ef88b77","verified":"dd0eb64e71ed189e4caee8a7d305c014b39061d29d0bf15bee1a50d8f75e0308"} -->
