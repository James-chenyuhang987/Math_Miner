# 在 Math Miner 中比较两种 Lean 重放顺序

一次重放有两个工作槽。如果一个槽检查只有一步的独立任务，另一个槽依次处理一条十步链，那么晚启动第一步可能使最后几个任务只能串行完成。这里试验一种简单的排序法，让通往较多后续步骤的就绪任务早点开始。

## 使用

从仓库根目录运行。前一条命令利用已归档的历史耗时计算两种模拟结果，可以单独执行。后两条会创建新运行并实际检查证明。

```sh
P=examples/erdos-733-profile
A=verified/erdos-733-profile
R=.math-miner/733-schedule
python3 -m math_miner schedule "$P" "$A" --jobs 2
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --order depth --keep-going
```

| 模式 | 就绪任务之间如何选择 |
| --- | --- |
| `plan`，默认 | 依次取冻结计划中靠前的任务。 |
| `depth` | 优先选择从当前任务到任一终点所经过的最大任务数较多者。并列时仍按计划顺序。 |

两种模式都由 SQLite 事务检查任务是否已经完成、被领取、缺少上游或有数学缺口。顺序只影响可领取任务之间的选择，人工领取、失败释放、重试、目标及最终验收沿用原流程。旧运行可换一种顺序继续。

[Voirilean 的 WorkerEngine](https://github.com/CyanTachyon/Voirilean/blob/7c531b4b43e4a135665040c7fc9b7bd324feb315/backend/src/main/kotlin/dev/voirilyn/voirilean/worker/WorkerEngine.kt#L23-L68)展示了并行工作槽如何与任务状态分开管理。[Dask 的任务排序说明](https://docs.dask.org/en/stable/order.html)讨论了依赖约束以外的选择空间和内存成本。本项目的[本地排序和模拟算法](../math_miner/schedule.py)独立实现，使用已审阅的 Lean 任务图。没有执行外部调度代码或上传证明。

## 如何读报告

- **实测** `observed` 使用历史记录里的实际起止时刻。检查跨度从第一次 Lean 检查开始到最后一次结束，包含中间的空闲。累计检查时间把每次 Lean 检查耗时相加，可能大于跨度。峰值并发数由实际重叠的时间段计算。
- **模拟** `simulation` 假定每个任务耗时等于历史上成功通过的那一次，所有工作槽初始空闲，满足依赖便能立即接班。重试、排队、准备和最终整案验收均不计入模拟。失败或释放过的次数包括在 `excluded_attempts` 中。旧归档缺少历史时会报告缺失，不为其估计时长。
- **模型下界** 取成功检查总时长除以并发数与最长耗时依赖链之中的较大值。后者见 `critical_path_seconds`。实际调度只使用链的任务数，运行前不需要知道真实耗时。历史耗时可能随工作槽数量、缓存、CPU 争用而变化，所以这个下界只在上述模拟假设内成立。
- **归档证据** 命令先核对归档和案例。存在清单时要求摘要一致，`manifest: absent` 明确标注早期未附清单的历史。模拟不编译 Lean，不签发新回执。

## 固定历史耗时的模拟

下表采用两路并发，时间单位为秒。[原始报告](schedule-benchmark.json)中同时保留历史实测值。真实并发数并不总是 2，因此比较时应使用同一行的两列模拟结果。

| 历史案例 | 任务数 | 关键路径 | 模型下界 | 计划顺序 | 长链优先 |
| --- | ---: | ---: | ---: | ---: | ---: |
| [erdos-448](../verified/erdos-448/history.json) | 17 | 39.38 | 39.38 | 47.66 | 43.59 |
| [erdos-448-asymptotic](../verified/erdos-448-asymptotic/history.json) | 23 | 34.99 | 50.41 | 52.41 | 51.93 |
| [erdos-733-lower](../verified/erdos-733-lower/history.json) | 17 | 38.79 | 38.79 | 43.15 | 38.79 |
| [erdos-733-profile](../verified/erdos-733-profile/history.json) | 15 | 37.28 | 37.28 | 41.09 | 37.28 |
| [erdos-745](../verified/erdos-745/history.json) | 15 | 18.49 | 26.78 | 29.28 | 28.40 |
| [erdos-745-curve](../verified/erdos-745-curve/history.json) | 19 | 28.23 | 28.77 | 33.16 | 30.78 |
| [erdos-745-ranks](../verified/erdos-745-ranks/history.json) | 30 | 37.15 | 46.16 | 52.15 | 47.19 |
| [erdos-745-tightness](../verified/erdos-745-tightness/history.json) | 27 | 41.46 | 71.99 | 74.50 | 72.65 |
| [erdos-745-transfer](../verified/erdos-745-transfer/history.json) | 37 | 86.95 | 86.95 | 102.02 | 86.95 |
| [erdos-745-weak](../verified/erdos-745-weak/history.json) | 9 | 26.64 | 26.64 | 26.64 | 26.64 |
| [erdos-745-window](../verified/erdos-745-window/history.json) | 38 | 67.16 | 102.68 | 117.41 | 102.95 |

这批历史里，10 个案例的模拟跨度缩短，1 个不变。有些任务图会反过来。例如一个独立任务耗时 10 秒，另有两条各含两个 1 秒任务的链。先启动独立任务，双并发可以在 10 秒结束。长链优先先启动两条链，独立任务要到第 1 秒才能开始，总耗时 11 秒。[回归测试](../tests/test_schedule.py)保留了这一反例。

## 真实重放对照

同一台电脑上依次运行两个案例，每个案例分别做四次。对第一例使用计划、长链、长链、计划的顺序，第二例顺序反转。每轮独立创建任务数据库，复用同一份受信任本地支持模块构建。每轮都通过完整回执相等性及带运行目录的归档检查，再清理该轮的临时运行。

| 案例 | 顺序 | 平均准备 | 平均检查跨度 | 平均重放与整案验收 |
| --- | --- | ---: | ---: | ---: |
| [erdos-733-profile](../examples/erdos-733-profile/README.md) | 计划顺序 | 56.260 | 41.600 | 56.675 |
| [erdos-733-profile](../examples/erdos-733-profile/README.md) | 长链优先 | 53.755 | 39.360 | 54.505 |
| [erdos-733-lower](../examples/erdos-733-lower/README.md) | 计划顺序 | 54.160 | 43.925 | 59.385 |
| [erdos-733-lower](../examples/erdos-733-lower/README.md) | 长链优先 | 56.470 | 41.215 | 56.730 |

表中单位为秒，每行取两轮记录的算术平均。8 次重放的最终回执和原案例均完全一致。两例的平均检查跨度分别缩短了 2.24 秒和 2.71 秒。

重放时单独记录准备耗时、任务检查跨度以及从重放到最终验收的总时长。每种次序每例仅两轮，结果用于本机排查和选择，无法据此推断其他论文或机器的平均加速比。

[实测脚本](../scripts/benchmark_schedule.py)仅在已有带构建索引的本地运行和带清单的匹配归档时使用。复现实验会重新执行整个案例四次，原运行保留。

```sh
python3 -m scripts.benchmark_schedule examples/erdos-733-profile \
  verified/erdos-733-profile .math-miner/erdos-733-profile-verified
python3 -m scripts.benchmark_schedule examples/erdos-733-lower \
  verified/erdos-733-lower .math-miner/erdos-733-lower-verified --depth-first
```
