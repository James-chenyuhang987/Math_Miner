# 从空环境重放 Lean 成品

适用于已有验收回执、可以重现同一证明的本地运行。这个检查可能耗时较长，尤其是导入整个 Mathlib 的案例。

## 三种检查的区别

| 命令 | 核对范围 | 是否执行 Lean |
| --- | --- | --- |
| `check-archive CASE ARCHIVE --run RUN` | 从证明项重建成品文本，对照回执、输入、任务队列及已有清单 | 否 |
| `export CASE RUN NEW_ARCHIVE --leanchecker` | 重新检查交付证明、公理和实际依赖，在各模块的导入环境中重放项目模块 | 是 |
| `replay-imports CASE RUN ARCHIVE` | 从空环境重放 Solution 及它导入的声明，前后核对运行和归档 | 是 |

[Lean 4.30.0 的检查器源码](https://github.com/leanprover/lean4/blob/v4.30.0/src/LeanChecker.lean#L39-L44)展示了两种重放方式。指定 `--fresh` 时，Lean 从空环境开始处理导入的常量。该步骤读取编译产物。单独用于题面对照、没有被 Solution 导入的 TargetSpec 和 Challenge 不在这一步的重放范围内。题面比对和公理审计仍由验收流程负责。

## 为什么逐模块重放需要按名称分组

[Lean 4.30.0 的模块选择逻辑](https://github.com/leanprover/lean4/blob/v4.30.0/src/LeanChecker.lean#L89-L111)把普通重放参数看作按点分隔的模块名前缀。指定 `Plane` 会同时选中 `Plane.Point`，不会选中 `PlaneExtra`。空环境重放只匹配指定模块。

在 [#732 的精确计数案例](../examples/erdos-732-sharp/README.md)中，`ProjectivePlane` 与它的四个子模块需要一起检查。Math Miner 选取已登记的最短父模块名，每组通常至多四个模块。一个父模块覆盖更多文件时整组单独运行。检查实际返回的模块名时，每个登记项须恰好出现一次，出现未登记的子模块也会报错。离线核对还会比对日志与清单的模块名单。

## 如何复现

以 [#733 的受限列表计数](../examples/erdos-733-degree-two/README.md)为例。在仓库根目录运行，使用一个新的运行目录。已有对应的已验收运行时，可以直接执行最后两条检查。

```sh
P=examples/erdos-733-degree-two
A=verified/erdos-733-degree-two
R=.math-miner/degree-two-check
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --order plan
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
python3 -m math_miner replay-imports "$P" "$R" "$A" --timeout 3600
```

如果已有依赖版本完全相同的可信 Lake 工程，可给 prepare 追加 `--reuse-dependencies` 和该工程路径。这样只复制 Lake 依赖。用 `build-reuse.json` 中的 `copied` 和 `bytes` 可以核对是否还取用了旧的项目构建产物。

## 如何读结果

1. 检查归档、冻结输入、任务队列、Lean 成品与回执一致，并取得同一运行的验收锁。
2. 执行 `lake build Solution`，记录本次运行的 `Solution.olean` 摘要。Lake 可以复用当前工程已有的构建。
3. 执行 `lake env leanchecker --verbose --fresh Solution`。退出码和明确的模块重放信息都要符合预期。默认给检查器 3600 秒，超时可用 `--timeout` 调整。
4. 重读运行和归档，核对输入、成品、回执及本地编译产物。成功时输出 `leanchecker_fresh`、模块名、工具链、目标数和 SHA-256 摘要。运行失败以非零状态退出。原归档不变。

本机编译产物的摘要用于识别本次重放所读的文件。跨机器复现时请优先对照证明源码和回执。本地重放仍需信任工具链与运行环境。此命令使用 Lean 自带内核，不执行 Comparator 或独立内核，也不提供针对不可信源码的隔离。更多背景见[该版本验证手册](https://lean-lang.org/doc/reference/4.30.0/ValidatingProofs/)。

## 已实际复核的案例

[各次运行的 JSON 报告](replay-imports-results.json)保留了 Lean 版本和三份文件摘要。每个结果都已对照该次运行的源码、回执和本地编译产物。时间是一次本机观测。

| 案例 | 复核范围 | 结果 |
| --- | --- | --- |
| [奇数和](../examples/odd-sum/case.json) | 单独的临时运行和导出，3 个任务，1 个目标，仅依赖 Lean | 从空环境重放通过，约 56 秒。临时导出未列入正式案例 |
| [Erdős #733 受限列表](../verified/erdos-733-degree-two/receipt.json) | 24 个任务，18 个目标，含 Mathlib | 从空环境重放通过，命令用时 11 分 28 秒 |
| [Erdős #733 剩余列表](../verified/erdos-733-dense/receipt.json) | 22 个任务，15 个目标，含 Mathlib | 从空环境重放通过，命令用时 11 分 46 秒 |
| [Erdős #664 完整设计](../verified/erdos-664-block-design/receipt.json) | 29 个任务，16 个目标，含 Mathlib 和锁定的上游模块 | 从空环境重放通过，命令用时 11 分 18 秒 |
| [Erdős #664 二重对数下界](../verified/erdos-664-loglog/receipt.json) | 23 个任务，15 个目标，含 Mathlib 和锁定的射影平面模块 | 从空环境重放通过，命令用时 11 分 35 秒 |
| [Erdős #732 精确首项常数](../verified/erdos-732-sharp/receipt.json) | 22 个任务，14 个目标，含 Mathlib、设计、分拆和素数定理模块 | 从空环境重放通过，命令用时 11 分 41 秒 |

第二次实验从只含项目文件的干净副本开始。仅复用锁定的 Lake 依赖，项目构建复用项为空，复制字节数为零。9 个项目支持模块全部重编译。以两个工作槽按计划顺序重放，与先前按依赖深度调度得到的[成品](../verified/erdos-733-degree-two/Solution.lean)、[回执](../verified/erdos-733-degree-two/receipt.json)及 [92 条依赖记录](../verified/erdos-733-degree-two/dependencies.json)逐字节一致。上表时间不含此前准备和整案重放。没有改动原归档。

第三次实验使用[第 40 批创建的干净副本](../updates/2026-12-15-40-verified-import-cache.md)。13 个支持模块全部重编译，22 个任务按计划顺序通过。重新比对了源码、回执和本机编译产物的 SHA-256。原归档与当次导出日志均保留。

第四次实验沿用[第 43 批](../updates/2026-12-15-43-erdos-664-block-design.md)验收用的运行目录，检查器的初始环境为空。未另开目录重编译项目。复核结束后，再次用 `check-archive --run` 核对清单、回执和证明项。

第五次实验从[第 48 批](../updates/2026-12-15-48-erdos-664-loglog.md)的干净副本开始，按锁文件恢复上游几何源码。只复用 Lake 依赖，重新编译 9 个项目支持模块。两个工作槽按计划顺序重放，得到的[成品](../verified/erdos-664-loglog/Solution.lean)、[回执](../verified/erdos-664-loglog/receipt.json)及 [61 条依赖记录](../verified/erdos-664-loglog/dependencies.json)与原先按依赖深度调度的结果逐字节相同。上表时间仅计入随后执行的 `replay-imports` 命令。

第六次实验从[第 53 批](../updates/2026-12-15-53-erdos-732-sharp.md)的干净副本开始，从固定版本的 PNT+ 源码恢复 8 个模块。只复用 Lake 依赖，重新编译项目支持模块，两个工作槽按计划顺序重放全部任务。[证明](../verified/erdos-732-sharp/Solution.lean)、[回执](../verified/erdos-732-sharp/receipt.json)与 [38 条依赖记录](../verified/erdos-732-sharp/dependencies.json)逐字节匹配按依赖深度调度的首次结果。随后运行 `replay-imports` 耗时 700.50 秒，核对了三份摘要。重建步骤见[精确计数案例](../examples/erdos-732-sharp/README.md#验收与复现)。

以上实验均使用 Lean 4.30.0 内核。按 [Comparator 的版本说明](https://github.com/leanprover/comparator)，内置的 `lake comparator` 从 Lean 4.35.0 起提供。本项目保留锁定的工具链，报告中 `comparator` 值为 `not_run`。
