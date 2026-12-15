# 从 Voirilean 到本地拆分实验

参考 [Voirilean 的 7c531b4](https://github.com/CyanTachyon/Voirilean/tree/7c531b4b43e4a135665040c7fc9b7bd324feb315)。这里记录独立实现的流程与实验。没有连接远程执行节点，未引入其服务端或运行外部仓库的脚本。

## 看了哪些实现

| 源码 | 解决的问题 | Math Miner 的取舍 |
| --- | --- | --- |
| [CardGraphValidator](https://github.com/CyanTachyon/Voirilean/blob/7c531b4b43e4a135665040c7fc9b7bd324feb315/backend/src/main/kotlin/dev/voirilyn/voirilean/jobs/CardGraphValidator.kt#L548-L569) | 子任务必须沿依赖边通向父任务 | 限于单次拆分。整篇论文可以有多个终点，这样一个中间结果能服务几个定理。 |
| [CardSplitService](https://github.com/CyanTachyon/Voirilean/blob/7c531b4b43e4a135665040c7fc9b7bd324feb315/backend/src/main/kotlin/dev/voirilyn/voirilean/jobs/CardSplitService.kt#L270-L313) | 预检完成后重新核对项目版本与拆分 | 保留原 SQLite 队列。预检后和新运行发布前各复查旧运行的冻结输入。旧队列可以继续提交独立证明。 |
| [SourceChecks](https://github.com/CyanTachyon/Voirilean/blob/7c531b4b43e4a135665040c7fc9b7bd324feb315/backend/src/main/kotlin/dev/voirilyn/voirilean/source/SourceChecks.kt#L257-L302) | 从源文件快速定位禁用词 | 我们的诊断侧重 Lean 展开后的引用与传递公理，能处理宏和自动证明产生的中间项。 |
| [WorkerEngine](https://github.com/CyanTachyon/Voirilean/blob/7c531b4b43e4a135665040c7fc9b7bd324feb315/backend/src/main/kotlin/dev/voirilyn/voirilean/worker/WorkerEngine.kt) | 统一执行诊断与验收，维护工作槽与日志 | 现有本机队列用有界并发执行候选证明，最终验收使用运行级排他锁。本轮没有引入远程调度或多租户隔离。 |

## 为什么先验证组合

单看每条引理类型正确，仍可能漏掉一个条件。例如精细上界只适用于正阈值。若把 x = 0 也放进取对数的步骤，就需要另一个处理端点的论证。提前写父定理组合项，能让 Lean 先检验接口衔接。

`split` 从旧快照建立临时 Lean 文件，把上游未完成声明和新引理临时列作假设。它检查父定理的原签名、组合项、其实际使用的假设与允许的公理，拒绝把原命题原样重述为子任务。通过只说明在这些假设下组合成立。预检不能证明每条假设可证，子引理仍要逐项验收。临时假设不写进新工程。原目标、题面文件与公理白名单保持不变。

拆分提案包含 `parent` 声明 ID、`helpers`、父证明直接使用的 `uses` 和 Lean 组合项 `proof`。子任务的 `requires` 可以引用其他子任务或原父声明的上游。新增引理沿用父节点的资料定位，以单独的 `statement` 与 `argument` 记录拆解理由。跨项目输入和 Lean 命令须事先审阅，本机执行环境不提供对不可信源码的隔离。

## 本机复现

以下命令创建两个独立目录。去掉 `--prepare` 只做拆分预检。旧任务表不发生迁移，放弃修订时可以直接回原运行继续。

```sh
P=examples/odd-sum
R=.math-miner/demo-before
S=.math-miner/demo-after
python3 -m math_miner demo "$R"
python3 -m math_miner split "$R" "$P"/split.json --prepare "$S"
python3 -m math_miner carry "$S" "$R"
python3 -m math_miner replay "$S" "$P"/proofs --overlay "$P"/split-proof --jobs 2
python3 -m math_miner trace "$S" --strict
```

`carry` 只在环境和依赖闭包均相同的情况下重检旧证明。已接受的块不会被覆盖。其余块按 ID 优先读取 overlay 中的整个 JSON 文件，缺失时回到原目录。覆盖文件损坏会触发输入错误。可以单独保留失败方案并比较不同拆分的验收结果。

## #448 的实测

把 [精细上界组合](../examples/erdos-448-asymptotic/splits/sharp/proposal.json)拆成两个可独立证明的右极限步骤。先按[案例说明](../examples/erdos-448-asymptotic/README.md)准备原队列，然后执行

```sh
P=examples/erdos-448-asymptotic
R=.math-miner/reproduce-448-tail
S=.math-miner/reproduce-448-split
python3 -m math_miner split "$R" "$P"/splits/sharp/proposal.json --prepare "$S"
python3 -m math_miner carry "$S" "$R"
python3 -m math_miner replay "$S" "$P"/proofs --overlay "$P"/splits/sharp --jobs 2
python3 -m math_miner trace "$S" --strict
```

[实验结果](../examples/erdos-448-asymptotic/splits/sharp/report.json)中，21 块不依赖这次变更，原证明在新环境重检通过。两个新引理、父任务及受影响的下游块共 4 块通过重放。25 块全部通过，原来的 13 个目标逐项保留。回执中目标题面 SHA-256 与原队列一致。该实验用已解决的定理检验修订流程，没有测量模型搜索成本。

## 如何读 trace

在临时文件里按验证队列中的项重新生成证明，用 Lean 分别遍历每条声明的类型与证明值，跟进同一模块内生成的辅助常量。遇到已登记声明时停止向下展开，记一条边。外部模块视作边界，另核对复用项直接引用的来源。这里的边是证明项中的语法引用，不能推断该引理在逻辑上不可替代。

- `unplanned` 给出实际使用却不在计划依赖闭包内的声明。
- `unreachable` 列出无法从任何最终目标沿实际依赖回溯到的声明。
- `unconfirmed_reuse` 表示复用项的证明值中未找到指定来源，需要检查是否改走了另一个中间定理。
- `--strict` 在这些项目非空时返回非零状态。普通模式仍可用于对照探索性计划。冗余的计划边可以保留说明数学思路，不要求它们全是 Lean 的直接引用。

后续扩展到多机时，优先考虑校验任务对应的环境摘要、隔离执行与结果复核。当前收益最大的检查发生在两个时刻，拆分时先试组合，交付时再查真实依赖。

### 从归档复核依赖记录

`check-archive` 读取已有的 `dependencies.json`，即使旧归档还没有文件清单，也核对成品摘要、目标、声明、类型引用与有向图。它和实际运行 `trace` 共用计划范围与可达性检查。用 `python3 scripts/check_updates.py --archives` 可汇总所有正式案例的直接引用数。每个案例内部一对声明只计一次，跨案例复用按各自的声明图分别计数。

离线工具不能确认一份自洽的依赖图确实来自 Lean 证明项。要复核实际引用，请对已经验收的运行重新执行 `trace RUN --strict`，将结果与该次归档比较。

## 重复实验的构建复用

[BuildSeedCache 的候选选择与恢复](https://github.com/CyanTachyon/Voirilean/blob/7c531b4b43e4a135665040c7fc9b7bd324feb315/backend/src/main/kotlin/dev/voirilyn/voirilean/worker/BuildSeedCache.kt#L311-L430)启发了第二轮实验。Math Miner 由使用者指定一个可信本地运行，检查编译器记录的导入关系和各产物 SHA-256，按依赖剔除发生变化的模块。保留 Lake 构建和完整的验收流程。对照结果与适用条件见[第 17 次更新](../updates/2026-12-14-17-build-reuse.md)。

## 有完整证明草稿时先找缺边

`trace` 以队列中已验收的证明为输入。若候选证明跨块引用了计划中未列出的声明，队列可能在这之前就因缺少上游而失败。新增的 `discover` 从一份准备好的题面和一个完整的候选证明目录出发，把可能的缺边提出来。执行过程不认领或提交原队列中的任务。

```sh
P=examples/odd-sum
R=.math-miner/discovery-base
N=.math-miner/discovery-revised
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner discover "$R" "$P"/proofs
python3 -m math_miner discover "$R" "$P"/proofs --prepare "$N"
python3 -m math_miner replay "$N" "$P"/proofs
python3 -m math_miner trace "$N" --strict
```

上面使用原例时，`add_requires` 应为空。将[专项测试](../tests/test_discover.py)中引用 `square_step` 的递推证明放入临时证明目录，就能看到一条计划外依赖。对于实际论文，先按以下顺序复核。

1. 在一个临时 Lean 文件里引入原声明的假设，再用临时名称编译候选证明。读取类型和证明项里的常量引用，包含指向后续任务的引用。若实际引用有环，停止并给出环路。
2. 仅向 `lean.declarations[].requires` 添加原依赖闭包外的引用，保留数学图、签名和目标契约。重新计算声明和任务顺序。分组造成的块级环路需要另行调整。
3. 在另一个文件中仅导入原来的 `Reuse`，按新顺序用原名和真实证明编译，重新审计公理，核对两次提取的引用。若输入变化、占位证明、引用漂移或不允许的公理导致检查失败，就不创建新队列。
4. `add_requires` 按声明给出要补的边。`changed_blocks` 列出受影响任务及其完整新前置任务表。未用声明和未确认复用保留在 `trace` 中，此时拒绝生成修订队列。报告的 `verification` 保持 `not_run`。指定 `--prepare` 的新队列从零次提交开始，须独立重放验收。若要纳入正式案例，还要把复核过的改动同步到源案例和数学说明。

输入要有全部签名和完整的证明项，且每个块的 JSON 文件要与原声明 ID 一致。只对受信任的 Lean 源码运行。该命令不从论文自动生成引理，也不推断某个出现的引用在数学上是否必需。

### 在两模型比较案例上恢复依赖

在临时副本中，从 `requires` 及相应数学节点的 `proof_dependencies` 同时去掉以下四条引用。保留独立题面和全部证明项。

| 使用者 | 移去的声明 |
| --- | --- |
| `energy-step` | `rank-squared`、`total-join` |
| `critical-distance` | `metric-actual` |
| `universal-pair` | `subsequence-equivalence` |

这影响了 15 个任务的前置条件。命令找回的正好是这四条引用。通过新队列重放 37 块后，15 项回执与 183 条实际引用都与[原验收归档](../verified/erdos-745-transfer/receipt.json)一致。原队列仍然是零次提交。[实验记录](discover-experiment.json)保留了受影响任务和 Lean 文件摘要。

## 工作槽与任务顺序

在本机并发重放阶段，还可以用[调度分析](scheduling.md)考察不同的就绪任务顺序。提早执行长链的第一步，有时可以缩短最后只剩一个任务运行的时间。详细记录包括模拟误差、真实 Lean 重放及一类反例。
