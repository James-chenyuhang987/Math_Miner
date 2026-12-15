# 2026-12-15 · 41 · 在日志中离线核对归档内容和历史回执表

## 为什么增加离线核对

[第 26 批](2026-12-15-26-receipt-links.md)支持在写入时检查归档并生成回执表。[第 33 批](2026-12-15-33-check-updates.md)可找出漏记的回执路径。文件名保持不变时，链接仍可能指向已损坏的内容。现在也能在阅读历史记录或接手其他副本时复核。

在项目根目录运行 `python3 scripts/check_updates.py --archives`。此选项可与[第 35 批](2026-12-15-35-journal-snapshot.md)的 `--since-last` 和 `--since HEAD` 合用。[使用说明](README.md#如何核对证明归档) · [检查工具](../scripts/check_updates.py) · [写入与回执表生成](../scripts/record_update.py)

## 实测

- 逐案从本地证明项重建 Lean 成品文本，核对题面、回执、证明图和已有清单。22 个正式归档中有 14 个带清单，共 260 项验收目标。该数包括辅助定理和判据。第 31、34 批涉及同一案例，汇总时只算一次。
- 10 张由工具生成的表格逐一核对，包括每行任务数、验收目标数、链接和合计。另用副本改动成品、回执、依赖记录、清单以及表格数字，均能在相应检查阶段发现。
- [日志回归](../tests/test_changelog.py)中有一个反例，代码块示例后紧接回执表时，多出的空行使核对误报。改用空行分隔段落后，26 项日志测试和全部 77 项回归通过。

## 限制

此命令只读，不编译 Lean，不验证归档来源。无清单的旧案例沿用已有一致性检查。外部模块缓存缺失会单独报告。人工撰写的数字、数学陈述和历史判断仍需人工复核。未改动旧详记或证明。

<!-- math-miner-snapshot-v1 {"docs":"838ac668abb45b28d0da6639a873a9b9b67a20fcfc1fc642cb47fbf9d98a1a06","examples":"52ef5bdef6bb76fdf6e819554ba7896e179888444ed738516cb9422705f030e3","indexes":"9a92a56bbdb9618e78253286e8ae9cb486571fed57da042ee3424619ea027d4d","math_miner":"3887b36f0a2d0436f7838e626dbb93f8f9fd467aa0d8f8addf8ece7864a15f90","root":"b371ff729be92f3f6c98697498f670b1821d278d970b2521a69a77ef38839417","scripts":"e5d061e7df28822490162c238e67a6f3300c9324165a7d05596f74b1cfdf13ce","tests":"7d21a413a05e90a5de1d8e0c0b1fff65f9921bbb1493ed0b4272e33a32c12bb4","updates":"99f3a618ca19db90fb558ed994dfcb9bec9a65528830ed1478abc6197876b107","verified":"e1f990bad5ba9e8a21c86711563e04bf20a26c8003873dbb70821e83a1bf6de8"} -->
