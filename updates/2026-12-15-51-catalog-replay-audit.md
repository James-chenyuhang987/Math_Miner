# 2026-12-15 · 51 · 交叉核对证明目录、空环境重放报告和验收归档

[第 41 批](2026-12-15-41-journal-archive-audit.md)核对归档与详记中的回执表，[第 49 批](2026-12-15-49-case-journal-index.md)建立案例查阅入口。读者还会通过证明目录和空环境重放说明查找验收信息。这些页面即使还保留着有效链接，也可能把不同案例的文件连在同一行，或保留过期目标数。

## 增加的核对

现在运行 `python3 scripts/check_updates.py --archives` 会同时核对以下内容。

- [证明目录](../verified/README.md)中的每行有同一案例的说明、Lean 成品、回执和正确的目标数。正式案例恰好各列一次。
- [空环境重放表](../docs/replay-imports.md)中的案例与 [JSON 报告](../docs/replay-imports-results.json)一一对应。核对任务数、目标数、工具链、状态及摘要格式。正式案例还需比对清单状态，并对源码和回执重算 SHA-256。

## 验证和边界

[34 项日志测试](../tests/test_changelog.py)通过。临时副本中调换案例链接、重复或漏列、改写任务和目标数、修改摘要及冒用 Comparator 状态，均能被检测。实际离线核对 27 个归档和 309 项验收目标，3 份正式重放报告的源码、回执摘要与原件相符。

奇数和的暂存示例只比对计划与报告格式，不计入正式归档。编译产物摘要只能离线核对格式，读取真实编译产物需要对应运行目录。本批检查未重新调用 Lean，也不鉴定报告来源。

<!-- math-miner-snapshot-v1 {"docs":"d2b0b6b9bbad242baa3b83b8b3972e75e1e848153ab06ec0a7ddf2fee9f46274","entries":"efba9f220585aa37f5e77daec1d1f47b97d793d0eca89676075c5e73eab8f0e3","examples":"2b6593d4a8ca06733d77d6ebc9e1db83f4511b87695e85585be2036806d5dce1","indexes":"dc454797abf824891d29b9f5a3d78f618a25b7414bc4aea74c2a78e051eff296","math_miner":"3887b36f0a2d0436f7838e626dbb93f8f9fd467aa0d8f8addf8ece7864a15f90","root":"8e886f277cdcda9d1906e3cf014b1ab40c23d56527d83385c8b2029c4eb82b28","scripts":"31618f0b44483e760473214ea086341e4ee6ef3940c80a4f0833fb709f1d36cf","tests":"7ba4aa095d73cc5a585eec1137f1218ac35c775d21e9d876388f98a26aa71050","updates":"8a2c5c01be63ff7c52952d2b022d799bd23c3f445cb7508918a364b512b58325","verified":"9f9618454f4f07f5dcdc81f4c9a34e3ecef77de6dc123bafce805d3abac2acb0"} -->
