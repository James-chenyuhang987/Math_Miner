# 2026-12-15 · 58 · 用 Erdős #732 的证明任务比较四款控制台

## 为什么先对比四款

沿用[第 53 批的数学蓝图](2026-12-15-53-erdos-732-sharp.md)和[第 56 批的重放记录](2026-12-15-56-erdos-732-sharp-replay.md)。参考 [Voirilean 的任务卡流程](https://github.com/CyanTachyon/Voirilean#工作接口与作业流程)与 [WorkerEngine 的工作槽管理](https://github.com/CyanTachyon/Voirilean/blob/main/backend/src/main/kotlin/dev/voirilyn/voirilean/worker/WorkerEngine.kt#L19-L58)，先让使用者比较查看依赖、批量派发、核对数学含义和协调并发这四种操作。

## 本次改动

- 在[本地对比页](../docs/console/index.html)提供星图、白瓷、手札和棱镜。点击图中等待的节点，可以找到当前能领取的上游。看板可拖放，也可通过点击分配。[四款截图](../docs/console/comparison.png)和[使用说明](../docs/console/README.md)一并保留。
- [导出脚本](../scripts/export_console.py)从案例、蓝图与归档中提取任务、声明名、数学说明和历史耗时。依赖图展示 22 个任务之间的 23 条边，保留原计划所有可达关系。这里的工作块依赖与 Lean 声明之间的引用分开计数。
- 四个界面共用[调度演练](../docs/console/replay.js)，可在计划顺序与长链优先之间切换。缺少前置、已有占用或已通过的任务不能重复领取。推进一步会同时扣除各工作槽消耗的模拟时间。

## 实际验证

- [数据测试](../tests/test_console.py)逐项比较导出数据、图的可达关系和调度顺序。[演练测试](../tests/console_replay.cjs)覆盖重复领取、任务释放、同时完成、状态恢复和两种顺序下的完整运行。全部 103 项单元测试通过。
- 用 Chromium 运行[浏览器测试](../tests/console_browser.cjs)，覆盖 320 到 1440 像素的八种屏宽、浅色和深色、点击与拖放、四款切换和从 12 项推进到 22 项。逐项检查图中节点后调整标签位置，窄屏改用前置、当前和下游三层展示。

## 限制

原归档使用两个并发槽。本页取归档前 12 个通过任务作为起点，另设四个模拟槽和两个进行中的任务。演练使用固定历史耗时，不能预测实际并发速度。此次未修改数学草稿或 Lean 源码，未对该案做新的 Lean 单文件编译或 Math Miner 整案验收，未写入真实任务队列。

<!-- math-miner-snapshot-v1 {"docs":"ecb252f86b4dacfe2a7a7f63f86cc4bb505a6571f6218a0d3517351c69e54fef","entries":"556d47afd867ea1b3037cfeb7803215b81ac04db7585a79c0db999d688cef931","examples":"25288cc44ab7c93c966056b4df0c87f2b51b56d76b334cb837221be8fcf784c8","indexes":"6bafe2c3a83f146612e9ec3294a5a0ac677dfc08676765085c388b9497463545","math_miner":"2805c5c25e0db1a31f47c9b1b68b9c3f52da38440ab297dc9e781c8a27d1dfc7","root":"29966e1232a2daab78e67a37507e4d0539d7ea4ec156ac7ffab09341b2ff71e7","scripts":"880683e82ca3d6419c6718095735c4bd8f163197a86cea6d96cbe0dc7ae55b03","tests":"a600d0fe52633a319bc9f4f587b096983f10950144c16264646fd74ed8b3a402","updates":"7705f5fc0a44a24f952c82f3a04d5b70b6edb0f5557f4ccbce6eee4ee9c938a5","verified":"ea9ba81e427a17e8b06c0854e76ada6c6186943b483a6351f90bdc2c70fef353"} -->
