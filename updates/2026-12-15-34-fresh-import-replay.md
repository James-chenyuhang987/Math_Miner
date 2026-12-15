# 2026-12-15 · 34 · 从空环境重放成品及其全部导入

[复现说明](../docs/replay-imports.md) · [两份实测报告](../docs/replay-imports-results.json) · [实现](../math_miner/release.py) · [命令行](../math_miner/__main__.py) · [测试](../tests/test_release.py)

## 验证范围

[第 16 批](2026-12-14-16-checked-export.md)的逐模块重放在已有导入环境中检查项目模块。现在可对已验收的运行单独执行 `replay-imports CASE RUN ARCHIVE`。检查器从空环境开始重放 Solution 及其导入声明。执行前后核对验收回执、队列中的证明项、冻结输入和编译产物，并检查重放消息是否确实指定了 Solution 与 `--fresh`。实现依据 [Lean 4.30.0 源码](https://github.com/leanprover/lean4/blob/v4.30.0/src/LeanChecker.lean#L39-L44)。

## 实测

- 奇数和临时案例的 3 个任务、1 个目标通过验收。空环境重放约 56 秒。临时归档未计入项目正式案例。
- 在干净副本重建[第 31 批](2026-12-15-31-erdos-733-degree-two.md)的案例。仅复用锁定的 Lake 依赖，复制的项目构建产物为 0 字节。9 个项目支持模块全部重新编译。按计划顺序用两个工作槽重放 24 个任务，整案 18 个目标通过。与原先按深度调度的证明和回执逐字节一致，严格追踪的 [92 条实际引用](../verified/erdos-733-degree-two/dependencies.json)也一致。[235 点示例](../examples/erdos-733-degree-two/Example235.lean)另外单文件编译通过。
- 在这份运行上执行含 Mathlib 的空环境重放，命令耗时 11 分 28 秒。输出中的成品与回执摘要已经对照项目归档，编译产物摘要已经对照本次运行。原有归档保持不变。
- 8 项发布测试和全量 65 项回归通过。原有的 `check-archive` 保持离线。

## 限制

本批没有新增数学目标。这里使用同一版本的 Lean 内核，读取本机编译产物。题面与公理由原验收另查。未运行 Comparator，也未使用独立内核。耗时为本机单次测量，不包含准备和任务重放。

## 归档核对

下表由日志工具离线核对归档后生成。此步骤不运行 Lean。

| 案例 | 任务数 | 验收目标与回执 | 证明 | 文件清单 |
| --- | ---: | ---: | --- | --- |
| [erdos-733-degree-two](../examples/erdos-733-degree-two/README.md) | 24 | [18](../verified/erdos-733-degree-two/receipt.json) | [Lean](../verified/erdos-733-degree-two/Solution.lean) | [已核对](../verified/erdos-733-degree-two/manifest.json) |

本表共 1 个案例，18 项验收目标。
