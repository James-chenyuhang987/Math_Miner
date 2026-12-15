# 2026-12-15 · 59 · 从当前命题到下一条定理，接入 Erdős 选题和本机进度

## 为什么调整首页

[第 58 批](2026-12-15-58-console-designs.md)用四个界面比较了同一轮调度。选定星图后，把[控制台首页](../docs/console/index.html)改成可日常使用的工作台。[原四款演练](../docs/console/designs.html)保留在单独页面。入口、截图和复测方法见[控制台说明](../docs/console/README.md)。

## 当前定理与验收证据

- [首页](../docs/console/desk.js)初次展示 [#732 的精确首项常数](2026-12-15-53-erdos-732-sharp.md)，说明计数对象、假设和极限，区分 22 个任务块与 14 个验收目标。点击声明可核对 Lean 类型和成品摘要，切换目标可沿[依赖图](../docs/console/layout.js)追溯证明。
- [导出脚本](../scripts/export_console.py)核对 28 个归档并生成[本地目录](../docs/console/library.js)，为各案例补充记号说明。保留 #732 的星图布局，其他案例按依赖自动分层。工作块之间的图边与 Lean 声明之间的直接引用分开计数。
- [本机服务](../scripts/console.py)仅监听回环地址。页面每隔约 4 秒读取一次指定运行，列出已领取任务与可优先处理的就绪块。服务检查冻结输入，只读访问 SQLite，不返回令牌和 Lean 证明项。切换定理不会领取任务。整案状态仍以验收回执为准。

## 如何选择下一题

[选题库](../docs/console/erdos.js)参考 [Erdős Problems](https://www.erdosproblems.com/) 和[社区索引](https://github.com/teorth/erdosproblems)，收录有公开数学解答、尚未在项目中验收的 [#607](https://www.erdosproblems.com/607)、[#716](https://www.erdosproblems.com/716)、[#748](https://www.erdosproblems.com/748)、[#728](https://www.erdosproblems.com/728)。每题有中文命题、原题、参考资料与待复核的拆分。输入其他题号或原题网址可以查找本地归档，或带入题号与链接后自行补写命题。

优先推荐 #607。三个不共线点给 [#733 的完整列表](../examples/erdos-733-lower/README.md)贡献 `[2, 2, 2]`，本题只记 `{2}`。工作台以 G(n) 记集合数，避免与 #732 的 F(n) 混淆。第 1、2 项分别核对去重映射和像集基数界。第 3 项可独立参考 `Lower733.finite_both` 与 `Miner733.erdos_733` 得到列表数的上界。最后合并第 2、3 项。另列 #733 与 #745 的项目延伸，明确与原题区分。

[定理计划](../docs/console/planner.js)可以添加、编辑、排序和移除自建条目，保存完整命题、来源、子目标与前置编号。支持备份和恢复整个计划。[蓝图导出](../docs/console/blueprint.js)将一条定理写为 ZIP，保留依赖关系及原始文本的行号，所有节点都留有待补证标记。

## 实际验证

- 全部 107 项 Python 单元测试通过。随后针对图布局和记号说明复跑[控制台测试](../tests/test_console.py)，7 项通过。[计划测试](../tests/console_plan.cjs)检查重复条目、无效依赖、旧备份、所有本地引用和星图坐标。Math Miner 读回四道原题、两条延伸、两份自建样例的 ZIP。实际下载 #607 后用 `plan --paper-only` 和 `graph` 复核了 4 个待补节点与 3 条证明依赖。
- Chromium 的[工作台测试](../tests/console_desk.cjs)覆盖桌面、触屏和 320 至 1536 像素的 11 种宽度，检查录入、编辑前置关系、备份恢复、搜索、目标切换及导出。逐案打开 28 个归档，核对 558 个任务块、641 条图上连线及目标可见性。[四款演练测试](../tests/console_browser.cjs)在深色、浅色外观下通过。
- [本机运行测试](../tests/console_live.cjs)在独立临时目录准备奇数和示例，领取、释放并重放到 3/3，通过 Lean 4.30.0 的 Math Miner 整案验收。核对了页面刷新、跨来源请求与写请求受限、令牌未暴露、冻结输入变化后显示上次结果。测试结束后关闭服务。

## 边界

选题库是人工核对的离线精选，未做全站同步。定理计划保存在当前浏览器，换浏览器或切换文件版与服务版时可用备份迁移。蓝图仍须对照原论文复核依赖、填写证明并建立 Lean 接口。本批未为推荐题新增 Lean 单文件编译或 Math Miner 整案验收，也未重跑 28 份既有证明。

<!-- math-miner-snapshot-v1 {"docs":"236c5b58e0f262bd15070ed23f0b22f6f355710776f6ef911f9fc82e1c8f22fc","entries":"e87cf04a55cec277ade3a6ffc602836388e3b54ff659d5b1efe6dfe347769fc6","examples":"25288cc44ab7c93c966056b4df0c87f2b51b56d76b334cb837221be8fcf784c8","indexes":"becc48026df861ff374874fb46ae88f172d5ebfda648ed762e7cde44bff19b6d","math_miner":"2805c5c25e0db1a31f47c9b1b68b9c3f52da38440ab297dc9e781c8a27d1dfc7","root":"17b57432ff7b84edf06f717933c2bed7848593dd59f834bd9f25ac9151542e69","scripts":"fd495eb68f160f2c8710ad8db2f8bec1e7ceb94d7031cef08c27a570e33073bb","tests":"7668c7b61fed4cda28facb042ec4a0981a158d9d8052942752fbb27bd28928e7","updates":"9b18dacc5eca0d40067f9db54743481a53196123428bfdbc3bfcce92af71478a","verified":"ea9ba81e427a17e8b06c0854e76ada6c6186943b483a6351f90bdc2c70fef353"} -->
