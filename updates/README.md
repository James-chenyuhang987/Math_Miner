# Math Miner 更新日志

[最新变更摘要](../CHANGELOG.md) · [按案例查阅](#按案例查阅) · [按批次查阅](#历次更新) · [如何续写](#如何续写) · [核对验收记录](#如何核对证明归档)

每批更新保留一份 Markdown 详记。编号从 01 起跨日连续递增，日期采用新加坡时间。后续修正另记一批并链接原记录，便于还原当时的验证状态。

目录中的「后续引用」指向正文里直接链接了该记录的较新批次。可以从早期的开放问题追到后续的证明或更正。例如第 29 批给出共点增长常数，第 31 批排除了它也是全部列表增长常数的可能。引用关系由工具根据详记中的相对链接整理，代码示例不计入。

## 按案例查阅

点击案例查看证明说明，点击回执查看验收结果。批次按新到旧排列。每批在同一案例下只列一次，优先列入直接链接回执的批次。其他相关批次链接了该案例的源码、证明、说明或其他归档文件。只在正文中写了题号、没有链接的批次不计入本表。

<!-- math-miner-cases:start -->

| 案例 | 回执 | 引用回执的批次 | 其他相关批次 |
| --- | --- | --- | --- |
| [有限布尔立方的击中集上界](../examples/cube-hitting/README.md) | [cube-hitting](../verified/cube-hitting/receipt.json) | [45](2026-12-15-45-cube-hitting.md) | — |
| [Erdős #448 · 因子分布与零密度例外集](../examples/erdos-448/README.md) | [erdos-448](../verified/erdos-448/receipt.json) | [26](2026-12-15-26-receipt-links.md)、[06](2026-12-13-06-erdos-448-negative.md) | — |
| [Erdős #448 · 尾部指数与极限概率测度](../examples/erdos-448-asymptotic/README.md) | [erdos-448-asymptotic](../verified/erdos-448-asymptotic/receipt.json) | [26](2026-12-15-26-receipt-links.md)、[12](2026-12-14-12-erdos-448-asymptotic.md) | [13](2026-12-14-13-split-and-trace.md)、[11](2026-12-14-11-verified-imports.md) |
| [Erdős #664：c=2/5 的部分设计反例](../examples/erdos-664/README.md) | [erdos-664](../verified/erdos-664/receipt.json) | [26](2026-12-15-26-receipt-links.md)、[24](2026-12-15-24-record-updates.md) | [04](2026-12-13-04-erdos-664-logarithmic-bound.md) |
| [Erdős #664 · 完整设计的任意固定系数反例与显式立方根下界](../examples/erdos-664-block-design/README.md) | [erdos-664-block-design](../verified/erdos-664-block-design/receipt.json) | [44](2026-12-15-44-erdos-664-block-design-replay.md)、[43](2026-12-15-43-erdos-664-block-design.md) | [48](2026-12-15-48-erdos-664-loglog.md) |
| [Erdős #664 · 完整设计的对数除以二重对数下界](../examples/erdos-664-loglog/README.md) | [erdos-664-loglog](../verified/erdos-664-loglog/receipt.json) | [52](2026-12-15-52-erdos-664-loglog-replay.md)、[48](2026-12-15-48-erdos-664-loglog.md) | — |
| [Erdős #732：块相容序列的双边计数估计](../examples/erdos-732/README.md) | [erdos-732](../verified/erdos-732/receipt.json) | [26](2026-12-15-26-receipt-links.md)、[24](2026-12-15-24-record-updates.md) | [54](2026-12-15-54-journal-trace-consistency.md)、[53](2026-12-15-53-erdos-732-sharp.md) |
| [Erdős #732 · 块相容列表计数的精确首项常数](../examples/erdos-732-sharp/README.md) | [erdos-732-sharp](../verified/erdos-732-sharp/receipt.json) | [56](2026-12-15-56-erdos-732-sharp-replay.md)、[53](2026-12-15-53-erdos-732-sharp.md) | [57](2026-12-15-57-offline-source-tar.md)、[54](2026-12-15-54-journal-trace-consistency.md) |
| [Erdős #733 · 线相容序列的计数上界](../examples/erdos-733/README.md) | [erdos-733](../verified/erdos-733/receipt.json) | [26](2026-12-15-26-receipt-links.md)、[05](2026-12-13-05-erdos-733-line-profile-upper.md) | [03](2026-12-12-03-real-case-validation.md) |
| [Erdős #733 · 每个配置点至多属于两条大直线的构造与计数](../examples/erdos-733-crossings/README.md) | [erdos-733-crossings](../verified/erdos-733-crossings/receipt.json) | [30](2026-12-15-30-erdos-733-crossings.md) | — |
| [Erdős #733 · 每点至多属于两条大直线时的精确增长常数](../examples/erdos-733-degree-two/README.md) | [erdos-733-degree-two](../verified/erdos-733-degree-two/receipt.json) | [34](2026-12-15-34-fresh-import-replay.md)、[31](2026-12-15-31-erdos-733-degree-two.md) | — |
| [Erdős #733 · 删去低例外点子族后仍保留归一化对数渐近](../examples/erdos-733-dense/README.md) | [erdos-733-dense](../verified/erdos-733-dense/receipt.json) | [42](2026-12-15-42-erdos-733-dense-replay.md)、[40](2026-12-15-40-verified-import-cache.md)、[39](2026-12-15-39-erdos-733-dense.md) | — |
| [Erdős #733 · 四方向网格迫使任意实现含有大量例外点](../examples/erdos-733-grid/README.md) | [erdos-733-grid](../verified/erdos-733-grid/receipt.json) | [37](2026-12-15-37-erdos-733-grid.md) | — |
| [Erdős #733 · 全直线计数的构造下界与双边估计](../examples/erdos-733-lower/README.md) | [erdos-733-lower](../verified/erdos-733-lower/receipt.json) | [27](2026-12-15-27-replay-order.md)、[26](2026-12-15-26-receipt-links.md)、[23](2026-12-15-23-erdos-733-lower.md) | [59](2026-12-15-59-theorem-desk.md) |
| [Erdős #733 · 共点直线列表的精确计数与分拆常数](../examples/erdos-733-pencil/README.md) | [erdos-733-pencil](../verified/erdos-733-pencil/receipt.json) | [29](2026-12-15-29-erdos-733-pencil.md) | — |
| [Erdős #733 · 全直线列表的精确扩张与子列极限](../examples/erdos-733-profile/README.md) | [erdos-733-profile](../verified/erdos-733-profile/receipt.json) | [27](2026-12-15-27-replay-order.md)、[26](2026-12-15-26-receipt-links.md)、[25](2026-12-15-25-erdos-733-profile.md) | — |
| [Erdős #733 · 允许稀少例外点的列表增长常数](../examples/erdos-733-sparse/README.md) | [erdos-733-sparse](../verified/erdos-733-sparse/receipt.json) | [36](2026-12-15-36-erdos-733-sparse.md) | — |
| [Erdős #733 · 平移拼接与需要大量例外点的列表数](../examples/erdos-733-sum/README.md) | [erdos-733-sum](../verified/erdos-733-sum/receipt.json) | [38](2026-12-15-38-erdos-733-sum.md) | — |
| [Erdős #745 · 第二大连通分量的临界阶与非临界对数常数](../examples/erdos-745/README.md) | [erdos-745](../verified/erdos-745/receipt.json) | [26](2026-12-15-26-receipt-links.md)、[09](2026-12-14-09-erdos-745-critical.md) | — |
| [Erdős #745 · 全实参数的公共子列与连续分布族](../examples/erdos-745-curve/README.md) | [erdos-745-curve](../verified/erdos-745-curve/receipt.json) | [26](2026-12-15-26-receipt-links.md)、[22](2026-12-15-22-erdos-745-curve.md) | — |
| [Erdős #745 · 临界随机图所有分量排名的同时估计](../examples/erdos-745-ranks/README.md) | [erdos-745-ranks](../verified/erdos-745-ranks/receipt.json) | [26](2026-12-15-26-receipt-links.md)、[14](2026-12-14-14-erdos-745-ranks.md) | — |
| [Erdős #745 · 临界分量序列的紧性与可求和指数](../examples/erdos-745-tightness/README.md) | [erdos-745-tightness](../verified/erdos-745-tightness/receipt.json) | [26](2026-12-15-26-receipt-links.md)、[15](2026-12-14-15-erdos-745-tightness.md) | [17](2026-12-14-17-build-reuse.md)、[16](2026-12-14-16-checked-export.md) |
| [Erdős #745 · 临界图两模型的整列分布比较](../examples/erdos-745-transfer/README.md) | [erdos-745-transfer](../verified/erdos-745-transfer/receipt.json) | [26](2026-12-15-26-receipt-links.md)、[20](2026-12-15-20-erdos-745-transfer.md) | — |
| [Erdős #745 · 有限排名与整列弱收敛](../examples/erdos-745-weak/README.md) | [erdos-745-weak](../verified/erdos-745-weak/receipt.json) | [26](2026-12-15-26-receipt-links.md)、[18](2026-12-14-18-erdos-745-weak.md) | — |
| [Erdős #745 · 两种随机图模型的统一临界窗](../examples/erdos-745-window/README.md) | [erdos-745-window](../verified/erdos-745-window/receipt.json) | [26](2026-12-15-26-receipt-links.md)、[10](2026-12-14-10-erdos-745-critical-window.md) | — |
| [Campos–Samotij 超图容器定理 A](../examples/hypergraph-containers/README.md) | [hypergraph-containers](../verified/hypergraph-containers/receipt.json) | [46](2026-12-15-46-hypergraph-containers.md) | — |
| [有限点线系统的容器收缩与计数](../examples/line-containers/README.md) | [line-containers](../verified/line-containers/receipt.json) | [47](2026-12-15-47-line-containers.md) | — |
| [Erdős 1942 · 整数分拆的递推与对数渐近](../examples/partition-growth/README.md) | [partition-growth](../verified/partition-growth/receipt.json) | [28](2026-12-15-28-partition-growth.md) | — |

<!-- math-miner-cases:end -->

## 如何续写

从项目根目录运行[日志工具](../scripts/record_update.py)。先将详记正文写入 UTF-8 文件，省略一级标题。下面的示例会预览将要写入的内容，去掉 `--dry-run` 后创建详记并同步两个索引。

```sh
python3 scripts/record_update.py profile-count \
  --topic 'Erdős #733' --title '全直线计数的边界检查' \
  --summary '补充空点集和单点集的边界例子。' \
  --body /path/to/note.md --dry-run
python3 -m unittest discover -s tests -p test_changelog.py -v
```

正文说明动机、改动、实际检查、限制与相关文件。详记中的相对链接以 `updates/` 为起点，摘要中的链接以仓库根目录为起点。文件名含空格时写成 `%20`，或用尖括号包住路径。证明记录要区分数学推导、Lean 单文件编译与 Math Miner 整案验收。新增验收案例时，在详记中直接链接对应的 `../verified/<案例>/receipt.json`。更正时另写新批次并指回原文，例如 `[第 29 批](2026-12-15-29-erdos-733-pencil.md)`。工具同步生成后续引用链接，旧详记保持原样。

可在上述命令中加上 `--case erdos-733-profile`。工具会调用 Math Miner 的离线归档检查，核对通过后将任务数、目标数、回执、Lean 成品和清单链接附到详记。涉及多个案例时可重复使用 `--case`。这一步不重新编译证明。续写时工具还会根据详记中的项目链接更新[案例表](#按案例查阅)，保留表格前后的手写说明。

## 如何检查漏记

在项目根目录运行[日志检查](../scripts/check_updates.py)。第一条命令适合普通源码副本，第二条还会对比当前工作目录与 Git 中的指定版本。

```sh
python3 scripts/check_updates.py
python3 scripts/check_updates.py --since HEAD
python3 scripts/check_updates.py --since-last
```

基础检查核对详记、目录、倒序摘要、本地链接和验收回执链接。加上 `--since HEAD` 可检查尚未提交的变化，包括暂存区的改动和 Git 可见的新文件。如果改了项目却没新增详记、改写了原有详记、Git 忽略了新详记，或新批次漏引新案例回执，检查会报告对应文件并以非零状态退出。回顾已提交的改动时，可用本轮开始前的提交号替换 `HEAD`。

检查只读取本地文件和 Git 数据。它核对的是整个比较范围内是否有新增记录，无法逐项判断文字是否准确覆盖了每个改动。默认只检查回执链接的路径。

### 提交前核对暂存区

当工作目录已有完整日志，但只暂存了部分文件时，可以单独核对下一次提交会包含的内容。

```sh
python3 scripts/check_updates.py --staged
python3 scripts/check_updates.py --staged --since-last --archives
```

第一条命令按暂存的版本检查详记、索引和链接。有提交历史时默认与 `HEAD` 比较，也能用 `--since REV` 指定起点。第二条同时检查文件摘要和正式证明归档，能识别日志与源码分别暂存了不同版本的情况。第一次提交前没有基准版本时，可用第二条核对本次日志记录的范围。

工具从 Git 对象中读取暂存的普通文件，在临时目录核对副本，结束时再次查看暂存区是否变化。不会自动暂存、提交或推送。未暂存的内容和仅执行 `git add -N` 的文件不参加检查。无法读取的对象、合并冲突、符号链接和子模块会明确报错。未入库的外部源码缓存会在离线结果中显示为缺失。

### 如何核对证明归档

```sh
python3 scripts/check_updates.py --archives
python3 scripts/check_updates.py --archives --since-last --since HEAD
```

第一条命令适合无 Git 的源码副本。第二条同时检查归档、上次记录后的改动和 Git 版本差异。

加上 `--archives` 后，工具逐案用证明项重建成品源码，核对题面、证明图、验收回执和已有清单。再比对由 `--case` 生成的回执表，检查每行的任务数、目标数、文件链接和全表合计。某个案例在多批出现时，总计中的目标只算一次。不同案例的目标分别计数，包括辅助引理和判据。

检查还会从每个正式案例的 `dependencies.json` 复算直接引用条数和从最终目标可达的声明数。漏掉声明、引用未登记的声明、有环或与证明计划不符时会指出案例。生成回执表前也会执行这些检查。需要确认 Lean 实际使用了哪些声明时，请在原验收运行上执行 `python3 -m math_miner trace RUN --strict` 并与归档比较。离线复算只读取已有的依赖记录。

工具还会检查[证明目录](../verified/README.md)中每行的说明、成品和回执是否对应同一案例，目标数是否准确，以及是否漏列或重复。对于[空环境重放表](../docs/replay-imports.md)列出的正式案例，工具会核对任务数、目标数、工具链和报告中的源码及回执 SHA-256。临时示例只比对计划与报告格式。本地编译产物未随归档分发，离线只能检查其摘要格式。

该命令只核对本地文件的一致性，不联网、不执行 Lean，也不验证签发者身份。较早的归档可能没有清单。缺少锁定的外部模块源码时，工具报告受影响的案例数，重新编译前要按相应案例说明取回源码。手写正文中的数学结论与数字仍需人工核对。

### 连续多批还没提交时

从第 35 批起，[续写工具](../scripts/record_update.py)会在新详记末尾写入一行 Markdown 隐藏注释，按目录记录文件摘要。每次完成一批后用 `python3 scripts/check_updates.py --since-last` 核对。即使今天还未提交，上一次记完之后再改同一个文件，也能看到发生变化的范围。这个选项无需 Git，可与 `--since HEAD` 同时使用。

从第 50 批起，续写前还会核对上一份记录覆盖的目录标题和倒序摘要。若旧文字有误，请保留原记录，另写更正并链接原批次。可以修改目录中的用法说明，续写时生成的案例表和后续引用也可正常更新。中间有手写批次时，工具会继续核对最近一次有摘要的历史范围，但无法据此恢复手写当时的工作目录状态。

摘要覆盖根目录的 Markdown、Python、Lean 文件和 `.gitignore`，以及 `docs`、`examples`、`math_miner`、`scripts`、`tests`、`verified`、两份索引和历次详记。六个项目目录下不计隐藏文件、隐藏目录和 Python 编译缓存。符号链接只记录链接文本。可见的临时文件也会计入，草稿请放在项目外或 `.math-miner/` 中。摘要按相对路径和文件内容生成，换行格式变化也可能影响结果。

本检查能发现文件变化，无法鉴定来源，也不能判断更新内容是否完整。手写且没有摘要的最新批次仍可用基础检查及 Git 对照。详记中的错误另开一批更正，避免改动已记录的内容。

## 历次更新

- [2026-12-12 · 01 · 独立数学蓝图与题面对齐](2026-12-12-01-blueprint-and-targets.md)
- [2026-12-12 · 02 · 修订续跑与诊断记录](2026-12-12-02-revision-and-diagnostics.md)
- [2026-12-12 · 03 · #733 与 #664 案例验收](2026-12-12-03-real-case-validation.md)
- [2026-12-13 · 04 · #664 显式对数下界](2026-12-13-04-erdos-664-logarithmic-bound.md)　后续引用 [24](2026-12-15-24-record-updates.md)、[43](2026-12-15-43-erdos-664-block-design.md)
- [2026-12-13 · 05 · Erdős #733 线相容序列上界](2026-12-13-05-erdos-733-line-profile-upper.md)　后续引用 [23](2026-12-15-23-erdos-733-lower.md)、[36](2026-12-15-36-erdos-733-sparse.md)
- [2026-12-13 · 06 · Erdős #448 因子分布与否定结论](2026-12-13-06-erdos-448-negative.md)
- [2026-12-14 · 07 · Math Miner 接入 GitHub](2026-12-14-07-github-repository.md)　后续引用 [24](2026-12-15-24-record-updates.md)
- [2026-12-14 · 08 · 固定外部来源与失败后续跑](2026-12-14-08-locked-sources-and-replay.md)
- [2026-12-14 · 09 · Erdős #745 的临界与非临界估计](2026-12-14-09-erdos-745-critical.md)
- [2026-12-14 · 10 · Erdős #745 固定边数与临界窗](2026-12-14-10-erdos-745-critical-window.md)
- [2026-12-14 · 11 · 按声明提取已验收证明](2026-12-14-11-verified-imports.md)　后续引用 [40](2026-12-15-40-verified-import-cache.md)
- [2026-12-14 · 12 · Erdős #448 的对数渐近与唯一极限分布](2026-12-14-12-erdos-448-asymptotic.md)
- [2026-12-14 · 13 · 参考 Voirilean 的拆分预检与真实依赖追踪](2026-12-14-13-split-and-trace.md)　后续引用 [27](2026-12-15-27-replay-order.md)
- [2026-12-14 · 14 · Erdős #745 临界随机图的全排名联合界](2026-12-14-14-erdos-745-ranks.md)
- [2026-12-14 · 15 · Erdős #745 分量序列的紧性阈值与极限样本](2026-12-14-15-erdos-745-tightness.md)
- [2026-12-14 · 16 · 从队列自动导出带清单的本地归档](2026-12-14-16-checked-export.md)　后续引用 [34](2026-12-15-34-fresh-import-replay.md)
- [2026-12-14 · 17 · 支持模块的构建复用与对照测试](2026-12-14-17-build-reuse.md)
- [2026-12-14 · 18 · Erdős #745 有限维收敛判据与公共子列](2026-12-14-18-erdos-745-weak.md)
- [2026-12-14 · 19 · 长期更新日志与一致性检查](2026-12-14-19-changelog.md)　后续引用 [24](2026-12-15-24-record-updates.md)
- [2026-12-15 · 20 · Erdős #745 两种临界图模型的整列分布比较](2026-12-15-20-erdos-745-transfer.md)　后续引用 [21](2026-12-15-21-discover-prerequisites.md)、[22](2026-12-15-22-erdos-745-curve.md)
- [2026-12-15 · 21 · 从候选 Lean 证明中补回遗漏依赖](2026-12-15-21-discover-prerequisites.md)
- [2026-12-15 · 22 · Erdős #745 全实参数的公共子列与连续分布族](2026-12-15-22-erdos-745-curve.md)
- [2026-12-15 · 23 · Erdős #733 的全直线构造与严格双边估计](2026-12-15-23-erdos-733-lower.md)　后续引用 [25](2026-12-15-25-erdos-733-profile.md)、[28](2026-12-15-28-partition-growth.md)、[29](2026-12-15-29-erdos-733-pencil.md)
- [2026-12-15 · 24 · 按新加坡日期续写日志并核对历史回执](2026-12-15-24-record-updates.md)　后续引用 [26](2026-12-15-26-receipt-links.md)、[32](2026-12-15-32-followup-links.md)
- [2026-12-15 · 25 · Erdős #733 的点对还原、精确扩张与子列极限区间](2026-12-15-25-erdos-733-profile.md)　后续引用 [29](2026-12-15-29-erdos-733-pencil.md)、[30](2026-12-15-30-erdos-733-crossings.md)、[36](2026-12-15-36-erdos-733-sparse.md)、[38](2026-12-15-38-erdos-733-sum.md)
- [2026-12-15 · 26 · 自动核对验收归档并生成 Markdown 回执表](2026-12-15-26-receipt-links.md)　后续引用 [32](2026-12-15-32-followup-links.md)、[33](2026-12-15-33-check-updates.md)、[41](2026-12-15-41-journal-archive-audit.md)
- [2026-12-15 · 27 · Lean 任务的长链优先调度与八轮重放对照](2026-12-15-27-replay-order.md)
- [2026-12-15 · 28 · Erdős 1942 年整数分拆的对数渐近](2026-12-15-28-partition-growth.md)　后续引用 [29](2026-12-15-29-erdos-733-pencil.md)、[31](2026-12-15-31-erdos-733-degree-two.md)、[36](2026-12-15-36-erdos-733-sparse.md)、[53](2026-12-15-53-erdos-732-sharp.md)
- [2026-12-15 · 29 · 共点直线列表与整数分拆的一一对应](2026-12-15-29-erdos-733-pencil.md)　后续引用 [30](2026-12-15-30-erdos-733-crossings.md)、[31](2026-12-15-31-erdos-733-degree-two.md)、[32](2026-12-15-32-followup-links.md)
- [2026-12-15 · 30 · 共享交点的几何构造与受限列表上界](2026-12-15-30-erdos-733-crossings.md)　后续引用 [31](2026-12-15-31-erdos-733-degree-two.md)、[38](2026-12-15-38-erdos-733-sum.md)
- [2026-12-15 · 31 · 两份分拆的配对编码与受限列表的精确增长常数](2026-12-15-31-erdos-733-degree-two.md)　后续引用 [32](2026-12-15-32-followup-links.md)、[34](2026-12-15-34-fresh-import-replay.md)、[36](2026-12-15-36-erdos-733-sparse.md)、[38](2026-12-15-38-erdos-733-sum.md)、[39](2026-12-15-39-erdos-733-dense.md)
- [2026-12-15 · 32 · 从历史批次直接查找后续进展](2026-12-15-32-followup-links.md)　后续引用 [33](2026-12-15-33-check-updates.md)、[49](2026-12-15-49-case-journal-index.md)
- [2026-12-15 · 33 · 用 Git 对照项目改动与新增记录](2026-12-15-33-check-updates.md)　后续引用 [35](2026-12-15-35-journal-snapshot.md)、[41](2026-12-15-41-journal-archive-audit.md)
- [2026-12-15 · 34 · 从空环境重放成品及其全部导入](2026-12-15-34-fresh-import-replay.md)　后续引用 [42](2026-12-15-42-erdos-733-dense-replay.md)
- [2026-12-15 · 35 · 在同一次提交前逐批核对文件变化](2026-12-15-35-journal-snapshot.md)　后续引用 [41](2026-12-15-41-journal-archive-audit.md)、[50](2026-12-15-50-protect-summary-history.md)、[55](2026-12-15-55-staged-journal-check.md)
- [2026-12-15 · 36 · 例外点占比趋零时的精确增长常数](2026-12-15-36-erdos-733-sparse.md)　后续引用 [37](2026-12-15-37-erdos-733-grid.md)、[39](2026-12-15-39-erdos-733-dense.md)
- [2026-12-15 · 37 · 四方向网格迫使任何实现含有线性数量的例外点](2026-12-15-37-erdos-733-grid.md)　后续引用 [38](2026-12-15-38-erdos-733-sum.md)、[39](2026-12-15-39-erdos-733-dense.md)
- [2026-12-15 · 38 · 平移拼接与需要大量例外点的列表数](2026-12-15-38-erdos-733-sum.md)　后续引用 [39](2026-12-15-39-erdos-733-dense.md)
- [2026-12-15 · 39 · 删去低例外点子族后仍保留归一化对数渐近](2026-12-15-39-erdos-733-dense.md)　后续引用 [40](2026-12-15-40-verified-import-cache.md)、[42](2026-12-15-42-erdos-733-dense-replay.md)
- [2026-12-15 · 40 · 在一次计划加载中复用已核对的上游声明](2026-12-15-40-verified-import-cache.md)　后续引用 [42](2026-12-15-42-erdos-733-dense-replay.md)
- [2026-12-15 · 41 · 在日志中离线核对归档内容和历史回执表](2026-12-15-41-journal-archive-audit.md)　后续引用 [49](2026-12-15-49-case-journal-index.md)、[51](2026-12-15-51-catalog-replay-audit.md)
- [2026-12-15 · 42 · 剩余列表案例通过空环境导入重放](2026-12-15-42-erdos-733-dense-replay.md)
- [2026-12-15 · 43 · 完整设计的任意固定系数反例与定量交数下界](2026-12-15-43-erdos-664-block-design.md)　后续引用 [44](2026-12-15-44-erdos-664-block-design-replay.md)、[45](2026-12-15-45-cube-hitting.md)、[46](2026-12-15-46-hypergraph-containers.md)、[48](2026-12-15-48-erdos-664-loglog.md)
- [2026-12-15 · 44 · 完整设计案例通过空环境导入重放](2026-12-15-44-erdos-664-block-design-replay.md)
- [2026-12-15 · 45 · 相交集合的击中概率上界](2026-12-15-45-cube-hitting.md)　后续引用 [46](2026-12-15-46-hypergraph-containers.md)、[47](2026-12-15-47-line-containers.md)、[48](2026-12-15-48-erdos-664-loglog.md)
- [2026-12-15 · 46 · 形式化 Campos–Samotij 定理 A](2026-12-15-46-hypergraph-containers.md)　后续引用 [47](2026-12-15-47-line-containers.md)、[48](2026-12-15-48-erdos-664-loglog.md)
- [2026-12-15 · 47 · 线交数受限集合的容器收缩与总数](2026-12-15-47-line-containers.md)　后续引用 [48](2026-12-15-48-erdos-664-loglog.md)
- [2026-12-15 · 48 · 完整设计达到对数除以二重对数的交数下界](2026-12-15-48-erdos-664-loglog.md)　后续引用 [52](2026-12-15-52-erdos-664-loglog-replay.md)
- [2026-12-15 · 49 · 从案例和验收回执反查更新历史](2026-12-15-49-case-journal-index.md)　后续引用 [50](2026-12-15-50-protect-summary-history.md)、[51](2026-12-15-51-catalog-replay-audit.md)
- [2026-12-15 · 50 · 续写前核对旧标题和摘要，保留手写批次](2026-12-15-50-protect-summary-history.md)
- [2026-12-15 · 51 · 交叉核对证明目录、空环境重放报告和验收归档](2026-12-15-51-catalog-replay-audit.md)　后续引用 [54](2026-12-15-54-journal-trace-consistency.md)
- [2026-12-15 · 52 · 二重对数下界通过干净副本和空环境重放](2026-12-15-52-erdos-664-loglog-replay.md)
- [2026-12-15 · 53 · 块相容列表计数的精确首项常数与父子模块重放](2026-12-15-53-erdos-732-sharp.md)　后续引用 [54](2026-12-15-54-journal-trace-consistency.md)、[56](2026-12-15-56-erdos-732-sharp-replay.md)、[57](2026-12-15-57-offline-source-tar.md)、[58](2026-12-15-58-console-designs.md)、[59](2026-12-15-59-theorem-desk.md)
- [2026-12-15 · 54 · 从每个归档的依赖记录复算声明与引用条数](2026-12-15-54-journal-trace-consistency.md)
- [2026-12-15 · 55 · 提交前只用 Git 暂存的文件核对更新记录](2026-12-15-55-staged-journal-check.md)
- [2026-12-15 · 56 · 精确首项常数的空环境重放与源码恢复](2026-12-15-56-erdos-732-sharp-replay.md)　后续引用 [57](2026-12-15-57-offline-source-tar.md)、[58](2026-12-15-58-console-designs.md)
- [2026-12-15 · 57 · 直接从固定提交的源码包恢复 Lean 模块](2026-12-15-57-offline-source-tar.md)
- [2026-12-15 · 58 · 用 Erdős #732 的证明任务比较四款控制台](2026-12-15-58-console-designs.md)　后续引用 [59](2026-12-15-59-theorem-desk.md)
- [2026-12-15 · 59 · 从当前命题到下一条定理，接入 Erdős 选题和本机进度](2026-12-15-59-theorem-desk.md)　后续引用 [60](2026-12-15-60-results.md)
- [2026-12-15 · 60 · 新增已验收定理的成果页](2026-12-15-60-results.md)
