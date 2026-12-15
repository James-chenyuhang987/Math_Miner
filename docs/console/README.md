# Math Miner 星图控制台

用浏览器打开仓库里的 [index.html](index.html) 即可离线使用。初次打开时，左侧是最近完成的 [Erdős #732 精确首项常数](../../examples/erdos-732-sharp/README.md)，右侧是推荐的 [Erdős #607](https://www.erdosproblems.com/607)。页面会记住你选的定理和顺序。

![星图工作台显示已验收的 #732、待证的 #607 和证明依赖图](workbench.png)

## 读懂当前定理

- 看到**已整案验收**时，点 Lean 声明名可查看类型、数学论证、工具链与成品的 SHA-256。以 #732 为例，22/22 统计通过的任务块，「全部目标」里有 14 个[回执目标](../../verified/erdos-732-sharp/receipt.json)。一个任务块可能含多条声明。点星图节点可检查其前置、下游和证明思路。其余案例按依赖自动分层，长链可滚动查看。窄屏保留所选任务的前置、下游与完整任务列表。
- 连接本地运行后，**当前运行**显示冻结计划里的目标，优先定位已领取的任务或可做的上游。顶部显示领取人和任务名。即使所有任务块都通过，仍须查看独立的整案回执。
- 在**蓝图草稿或待拆分**阶段，工作台显示完整命题、子目标和参考资料。点击「设为当前」会切换计划，不会启动 Lean。

## 成果

「成果」收录 28 个案例、323 项已通过整案验收的 Lean 定理声明，涵盖主定理、推论和单独验收的目标。页面默认展开 #732 的精确首项常数案例。其余案例可点开查看，搜索支持题号、命题片段和 Lean 声明名。 [成果页](index.html#results) · [归档快照](library.js)

每个案例都能打开 `Solution.lean` 和 `receipt.json`。点击一条命题可查看具体的 Lean 类型和证明思路，也可将它调到工作台查看证明依赖。两个归档文件在离线版和本机服务版中都可访问。

## 选择下一条定理

在「选题库」输入题号、关键词或粘贴原题链接。每题附完整命题、资料和三个待核对的子目标。点击「加入下一条」后可以在「定理计划」中调整顺序，也可以移回选题库。若题号不在精选中，页面会提示已有的相关归档，支持带入题号和链接，留给你核对并补写命题。

| 已有数学解答的原题 | 为什么值得形式化 | 参考资料 |
| --- | --- | --- |
| [#607 直线点数集合](https://www.erdosproblems.com/607) | 三个不共线点在 [#733 的完整列表](../../examples/erdos-733-lower/README.md)中给出 `[2, 2, 2]`，本题只记 `{2}`。去重后的像集大小不超过原列表数，适合先做。 | [Szemerédi–Trotter 定理 4](https://trotter.math.gatech.edu/papers/38.pdf#page=10) |
| [#716 三元超图的 (6,3) 定理](https://www.erdosproblems.com/716) | 先处理共用两个顶点的超边，再转为图中的三角形计数。 | [Mathlib 三角形移除引理](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Triangle/Removal.html) |
| [#748 无和子集计数](https://www.erdosproblems.com/748) | 对照已有的[超图容器模块](../../examples/hypergraph-containers/README.md)，检查能复用的覆盖和计数步骤。 | [Ben Green 的证明](https://arxiv.org/abs/math/0304058) |
| [#728 阶乘整除](https://www.erdosproblems.com/728) | 可以从已有 Lean 证明的讲解反推整除、赋值和参数选择的分工。 | [Nat Sothanaphan 的讲解](https://arxiv.org/abs/2601.07421) |

为区分两个计数问题，工作台用 $F(n)$ 表示 #732 的列表数，用 $G(n)$ 表示 #607 原题所称的 $F(n)$。#607 的建议路线先把全直线列表映射到点数集合，再用 `Lower733.finite_both` 比较全直线列表与可选直线列表，最后应用 `Miner733.erdos_733` 的上界。点「完整命题」可直接核对这两条 Lean 声明。

[选题数据](erdos.js)是 2026-12-15 人工核对的离线精选，参考 [Erdős Problems](https://www.erdosproblems.com/) 和[社区题目索引](https://github.com/teorth/erdosproblems)。页面不抓取全站。外部证明、项目延伸和本地验收分别标注。初始计划还含 #733 稠密列表平方抽样判据和 #745 有理临界参数下的前缀收敛两条延伸目标。

## 添加、备份和导出

1. 点「添加定理」，填写名称与完整命题。可附来源和每行一个的子目标。输入至少两项后，展开「设置子目标依赖」，点选每项所需的前置编号。前置写在前面，未选前置的项可并行核对。可以设为当前、排在下一条或放到计划末尾。
2. 进入「定理计划」调整顺序、编辑或删除自建定理。切换当前目标时，原有的未完成目标回到队尾。计划使用当前浏览器的本地存储。换浏览器、端口或在文件版和服务版间切换时，先「备份计划」，再在新页面「恢复备份」。确认恢复会替换该页面的现有计划。
3. 选择「导出蓝图」下载 ZIP。以 #607 为例，在仓库根目录运行下面的命令，第一行的 ZIP 路径换成实际下载位置，目标目录选用未使用的目录。

```sh
python3 -m zipfile -e ~/Downloads/math-miner-erdos-607.zip .math-miner/607-draft
python3 -m math_miner plan .math-miner/607-draft --paper-only
python3 -m math_miner graph .math-miner/607-draft
```

ZIP 中的 `source.txt` 是录入或整理的命题、子目标和来源说明。`case.json` 保留各项的前置关系，并把没有被其他子目标用到的末端节点连接到主命题。以 #607 为例，第 1 项先确定去重的含义，第 2 项依赖它来比较集合数和列表数。第 3 项可以独立核对已有的列表上界，最后由第 2、3 项合成主命题。

所有节点保留 `gaps`。证明依赖、原文定位和 Lean 接口尚需复核，参见[建立论文任务](../../README.md#用自己的论文建立任务)。备份 JSON 用于恢复整个计划，蓝图 ZIP 用于把一条定理送入 Math Miner。

## 查看本机队列

在仓库根目录运行下面的命令。已有 `prepare` 创建的运行时可直接执行第二行，换成对应目录。

```sh
python3 -m math_miner prepare examples/odd-sum .math-miner/odd-desk
python3 -m scripts.console .math-miner/odd-desk --port 8765
```

打开终端给出的本机地址。可在另一个终端中用 `python3 -m math_miner replay .math-miner/odd-desk examples/odd-sum/proofs --jobs 2` 对这个临时示例重放并验收。用 Ctrl+C 关闭控制台服务。

[本地服务](../../scripts/console.py)只监听 `127.0.0.1`，仅向页面提供指定运行的只读视图和控制台静态资源。页面约每 4 秒读取一次。服务核对冻结输入，按[长链优先](../../math_miner/schedule.py)推荐已就绪的任务，不返回领取令牌和 Lean 证明项。任务领取、释放和提交仍通过命令行完成。如果读取失败，页面会提示数据可能过期。

## 四款调度演练

在[演练页](designs.html)点击任一预览进入操作界面，顶部切换样式会保留当前演练。刷新演练页或点击「重置」可回到初始进度。点击「返回星图」回到工作台。

![四款控制台的同一轮调度演练](comparison.png)

| 方案 | 适合回答的问题 | 可以尝试的操作 |
| --- | --- | --- |
| 星图 | 最终目标卡在哪条证明上？ | 点击「极限合成」，沿提示跳到当前能做的上游任务。在窄屏下用下拉框查看每个任务的邻接关系。 |
| 白瓷 | 现在哪些任务可派？ | 在「可分配」中切换「长链优先」和「计划顺序」，观察第 15、16 项的顺序变化。 |
| 手札 | 这个 Lean 声明对应哪一步数学论证？ | 在上界、下界、合成三节间跳转。选「分拆编码」，对照[推导第 37 行](../../examples/erdos-732-sharp/derivation.md#L37)和声明名。 |
| 棱镜 | 任务和空闲槽如何配对？ | 把就绪任务拖到 W03 或 W04。也可以点卡片、选槽、分配，点检查中的任务可释放槽位。 |

### 一轮演练

点击「一键分配」填满可用槽位，然后用「推进一步」走到下一次模拟检查结束。并行任务同时扣除这段时间，剩余时间归零的任务一起通过并释放工作槽。等依赖齐全，后续任务才出现在可分配队列。释放尚未完成的任务后，下次从头检查。

例如「分拆编码」和「余数计数」通过后，可以分配「显式上界」。从「极限合成」回溯时，如果还有多条未完成的依赖链，界面会优先推荐可分配的上游任务。所有上游都在检查时，可以跳到对应工作槽查看进度。

「长链优先」按从当前任务到终点的最大任务数降序排列，计入任务自身。并列时遵循冻结计划顺序。「计划顺序」只按计划编号排序。两种方式都先排除已完成、已领取和缺少上游的任务。更多细节见[调度实验](../scheduling.md)。

### 演练数据和边界

- 使用[精确首项常数案例](../../examples/erdos-732-sharp/README.md)的 22 个工作块以及[实际检查历史](../../verified/erdos-732-sharp/history.json)。起点固定为按结束时间排列的前 12 项通过，面板显示的 55% 是 12/22 取整。任务按个数计进度，与耗时和验收目标数分开。
- 归档实际使用两个并发槽。[整案回执](../../verified/erdos-732-sharp/receipt.json)已有 14 个通过的验收目标。界面另设四个模拟槽，预置「平面构造」和「对数吸收」在检查中，留两个槽供试派。任务耗时取自历史成功记录，预置的剩余时间仅用于演示。
- 借鉴 [Voirilean 的任务卡与验收流程](https://github.com/CyanTachyon/Voirilean#工作接口与作业流程)和 [WorkerEngine 的工作槽管理](https://github.com/CyanTachyon/Voirilean/blob/main/backend/src/main/kotlin/dev/voirilyn/voirilean/worker/WorkerEngine.kt#L19-L58)。本地原型把证明依赖、任务领取和验收证据分开，沿用 Math Miner 的[排序规则](../../math_miner/schedule.py)。界面没有连接远程节点、SQLite 队列或 Lean。即使演练达到 100%，也不会生成新回执。
- [导出脚本](../../scripts/export_console.py)核对归档清单后，保留任务可达关系，去掉可以经其他任务到达的冗余边。图上有 23 条调度边。Lean 声明级的[实际引用记录](../../verified/erdos-732-sharp/dependencies.json)单独保存。星图的布局和手札的章节为本例编排。

## 复测

在仓库根目录运行以下命令。第一条核对验收归档并重新导出 [library.js](library.js) 和 [case.js](case.js)。第二条核对归档、只读运行、依赖可达性和两种排序，并在有 Node.js 时执行[计划测试](../../tests/console_plan.cjs)和[调度测试](../../tests/console_replay.cjs)。

```sh
python3 -m scripts.export_console
python3 -m unittest discover -s tests -p test_console.py -v
```

已安装 Playwright 和 Chromium 的开发环境可运行下面的[工作台](../../tests/console_desk.cjs)、[四款演练](../../tests/console_browser.cjs)与[本机运行](../../tests/console_live.cjs)测试。前两条只打开本地文件。最后一条需要 Lean 和本机回环端口，使用新建的临时奇数和案例，检查领取、释放、重放、失效提示与只读限制。

```sh
node tests/console_desk.cjs
node tests/console_browser.cjs
node tests/console_live.cjs
```
