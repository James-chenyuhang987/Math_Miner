# 2026-12-15 · 42 · 剩余列表案例通过空环境导入重放

[第 39 批](2026-12-15-39-erdos-733-dense.md)首次导出时逐模块重放了 17 个项目模块。[第 40 批](2026-12-15-40-verified-import-cache.md)为复测导入优化，从干净副本重新编译并复现了该案例。本次用该运行继续执行[第 34 批](2026-12-15-34-fresh-import-replay.md)增加的空环境重放。

## 结果

执行 `replay-imports`，从空环境对 Solution 及全部导入声明运行 `leanchecker --fresh`。命令完成用时 706.14 秒，包含重放前后的核对。另将[机器可读报告](../docs/replay-imports-results.json)中的成品和回执摘要分别与仓库原件核对，将编译产物摘要与实际重放的 Solution.olean 核对，三者都相符。随后再次以本机归档比对干净副本中的运行，输入、22 个任务的证明项、成品、回执和清单一致。

[使用说明](../docs/replay-imports.md) · [案例说明](../examples/erdos-733-dense/README.md) · [实际依赖](../verified/erdos-733-dense/dependencies.json)

## 限制

本批沿用 Lean 4.30.0 内核，未执行 Comparator。独立题面由先前的整案流程检查，未被 Solution 导入的题面模块不在本次重放范围内。没有新增数学目标或修改原始归档。

## 归档核对

下表由日志工具离线核对归档后生成。此步骤不运行 Lean。

| 案例 | 任务数 | 验收目标与回执 | 证明 | 文件清单 |
| --- | ---: | ---: | --- | --- |
| [erdos-733-dense](../examples/erdos-733-dense/README.md) | 22 | [15](../verified/erdos-733-dense/receipt.json) | [Lean](../verified/erdos-733-dense/Solution.lean) | [已核对](../verified/erdos-733-dense/manifest.json) |

本表共 1 个案例，15 项验收目标。

<!-- math-miner-snapshot-v1 {"docs":"981285f273ca38c4e6a38449549c2cabb7f0c1283bab0afcc4bcb84e9dcadcd2","examples":"091c46368e70ef067cfc309ad8955ded4d21696855b5f90fb050196f9036eccb","indexes":"84ed32dc96f5f93f59260c7a436837a33ef7d0edfca2ef0280b292f03cf7ebdf","math_miner":"3887b36f0a2d0436f7838e626dbb93f8f9fd467aa0d8f8addf8ece7864a15f90","root":"b371ff729be92f3f6c98697498f670b1821d278d970b2521a69a77ef38839417","scripts":"e5d061e7df28822490162c238e67a6f3300c9324165a7d05596f74b1cfdf13ce","tests":"7d21a413a05e90a5de1d8e0c0b1fff65f9921bbb1493ed0b4272e33a32c12bb4","updates":"3f17fd898c16c1670d999e2d6c0ddb3d43d49397baa272e40b2c02a9bf40dfb0","verified":"e1f990bad5ba9e8a21c86711563e04bf20a26c8003873dbb70821e83a1bf6de8"} -->
