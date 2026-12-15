# 2026-12-15 · 26 · 自动核对验收归档并生成 Markdown 回执表

## 把验收证据写进详记

[第 24 批](2026-12-15-24-record-updates.md)要求能从日志直接找到每份验收回执。手工复制任务数、链接和目标数时容易抄错，本批让[续写工具](../scripts/record_update.py)在写入前，从案例和归档重新核对这些信息。

按[用法](README.md)为每个要记录的验收案例传入一个 `--case`。重复的案例名仅列一次。只需记录数学推导、单文件编译或框架改动时，可以省略此参数。表中的目标数按每份回执分别相加，既包括主命题也包括引理、判据和其他独立核对的目标。

## 如何核对

[归档检查](../math_miner/archive.py)以保存的证明项重建 Lean 成品，核对源码、题面、回执和依赖图。提供文件清单的案例还要核对摘要。缺少清单的早期记录单独标明，表格不为它们补发清单。此功能保持只读，不改变旧案例、旧归档或旧详记。

[日志测试](../tests/test_changelog.py)覆盖重复名称、旧版归档、带清单归档、目录越界和成品被修改时拒绝落盘。本批使用全部已收录案例进行了预览和写入，记录的是此次核对时的项目状态。没有新增数学目标。

## 归档核对

下表由日志工具离线核对归档后生成。此步骤不运行 Lean。

| 案例 | 任务数 | 验收目标与回执 | 证明 | 文件清单 |
| --- | ---: | ---: | --- | --- |
| [erdos-732](../examples/erdos-732/README.md) | 9 | [4](../verified/erdos-732/receipt.json) | [Lean](../verified/erdos-732/Solution.lean) | 未提供 |
| [erdos-664](../examples/erdos-664/README.md) | 14 | [2](../verified/erdos-664/receipt.json) | [Lean](../verified/erdos-664/Solution.lean) | 未提供 |
| [erdos-733](../examples/erdos-733/README.md) | 10 | [3](../verified/erdos-733/receipt.json) | [Lean](../verified/erdos-733/Solution.lean) | 未提供 |
| [erdos-733-lower](../examples/erdos-733-lower/README.md) | 17 | [11](../verified/erdos-733-lower/receipt.json) | [Lean](../verified/erdos-733-lower/Solution.lean) | [已核对](../verified/erdos-733-lower/manifest.json) |
| [erdos-733-profile](../examples/erdos-733-profile/README.md) | 15 | [16](../verified/erdos-733-profile/receipt.json) | [Lean](../verified/erdos-733-profile/Solution.lean) | [已核对](../verified/erdos-733-profile/manifest.json) |
| [erdos-448](../examples/erdos-448/README.md) | 17 | [6](../verified/erdos-448/receipt.json) | [Lean](../verified/erdos-448/Solution.lean) | 未提供 |
| [erdos-448-asymptotic](../examples/erdos-448-asymptotic/README.md) | 23 | [13](../verified/erdos-448-asymptotic/receipt.json) | [Lean](../verified/erdos-448-asymptotic/Solution.lean) | 未提供 |
| [erdos-745](../examples/erdos-745/README.md) | 15 | [8](../verified/erdos-745/receipt.json) | [Lean](../verified/erdos-745/Solution.lean) | 未提供 |
| [erdos-745-window](../examples/erdos-745-window/README.md) | 38 | [11](../verified/erdos-745-window/receipt.json) | [Lean](../verified/erdos-745-window/Solution.lean) | 未提供 |
| [erdos-745-ranks](../examples/erdos-745-ranks/README.md) | 30 | [11](../verified/erdos-745-ranks/receipt.json) | [Lean](../verified/erdos-745-ranks/Solution.lean) | 未提供 |
| [erdos-745-tightness](../examples/erdos-745-tightness/README.md) | 27 | [15](../verified/erdos-745-tightness/receipt.json) | [Lean](../verified/erdos-745-tightness/Solution.lean) | [已核对](../verified/erdos-745-tightness/manifest.json) |
| [erdos-745-weak](../examples/erdos-745-weak/README.md) | 9 | [10](../verified/erdos-745-weak/receipt.json) | [Lean](../verified/erdos-745-weak/Solution.lean) | [已核对](../verified/erdos-745-weak/manifest.json) |
| [erdos-745-transfer](../examples/erdos-745-transfer/README.md) | 37 | [15](../verified/erdos-745-transfer/receipt.json) | [Lean](../verified/erdos-745-transfer/Solution.lean) | [已核对](../verified/erdos-745-transfer/manifest.json) |
| [erdos-745-curve](../examples/erdos-745-curve/README.md) | 19 | [16](../verified/erdos-745-curve/receipt.json) | [Lean](../verified/erdos-745-curve/Solution.lean) | [已核对](../verified/erdos-745-curve/manifest.json) |

本表共 14 个案例，141 项验收目标。
