# Math Miner · 数学挖矿

Math Miner 将已有数学论文的定义、定理和证明形式化为可编译、可复核的 Lean 4 项目。输入是目标定理、给出证明的原论文及必要的引用文献。输出包括与原文对应的 Lean 声明、完整的证明，以及能追溯每个结果来源和依赖的证明蓝图。早期实验以已有数学解答的 Erdős 问题为切入点。

## 运行框架

在 macOS 或 Linux 安装 Python 3.11+ 和 Elan 后，从项目根目录运行。示例固定使用 Lean 4.30.0，仅依赖 Lean 核心库。

```sh
python3 -m math_miner plan examples/odd-sum
python3 -m math_miner lookup 'Nat.mul_add' --limit 5
python3 -m math_miner demo .math-miner/odd-sum-run
```

示例用归纳法证明前 `n` 个正奇数之和为 `n²`。`Nat.mul_add` 在准备阶段通过 Lean 检查并复用。平方展开和递归展开可以同时开始，二者验收后才解锁归纳任务。`demo` 使用随例提供的证明项，便于复现流程。

[查看四个案例的 Lean 成品与验收回执](verified/README.md) · [更新日志](updates/README.md)

第一个论文案例是 [Erdős #732 的双边计数估计](examples/erdos-732/README.md)。案例包含 Alon 的下界与上界、[证明依赖图](examples/erdos-732/PROOF_GRAPH.md)、Lean 模块来源和可复现的证明任务。

第二个论文案例是 [Erdős #664 的部分设计反例与显式对数下界](examples/erdos-664/README.md)。它共享 #732 的射影平面源码，将 Alon 定理 2.1 的随机取样、排除小击中集和平均相交数落实为可验收的 Lean 任务。

第三个论文案例是 [Erdős #733 的线相容序列上界](examples/erdos-733/README.md)。从[五节点草稿](examples/erdos-733/draft/PROOF_GRAPH.md)扩展到[完整证明图](examples/erdos-733/PROOF_GRAPH.md)，覆盖欧氏平面富点直线、二进分桶和组合数乘积。

第四个论文案例是 [Erdős #448 的因子分布与否定结论](examples/erdos-448/README.md)。[原论文依赖图](examples/erdos-448/paper/PROOF_GRAPH.md)和 [Lean 执行图](examples/erdos-448/PROOF_GRAPH.md)分别记录原文证明和实际移植的有限计数证明。已验证严格事件的固定阈值界、原文 C4 的否定及两项上密度估计。

运行目录生成 `blueprint.json`、`plan.json`、`tasks/<任务>/README.md` 和持久任务状态库。`lean/Challenge.lean` 保存冻结接口，`lean/Solution.lean` 保存验收后的证明。`verification-lean-kernel-and-axiom-audit.json` 记录验收方式、目标声明、工具链和文件摘要。

### 用自己的论文建立任务

参考 [示例输入](examples/odd-sum/case.json) 创建一个案例目录，将预处理好的 UTF-8 论文或 LaTeX 文件放在目录内，并填入 `case.json` 与 `lean.foundation` 指向的基础定义文件。当前实现接收人工或外部工具整理过的证明材料与 Lean 声明。

也可以从原文的一段开始，先建立数学草稿，再补依赖和 Lean 声明。行号从 1 开始，包含两端。已有案例可用 `--paper-only` 在 Lean 部分编辑期间查看数学图。

```sh
python3 -m math_miner init .math-miner/odd-sum-draft examples/odd-sum/source.md \
  --target odd-sum --lines 9 11 --locator '奇数和证明' \
  --statement '前 n 个正奇数之和为 n²'
python3 -m math_miner plan .math-miner/odd-sum-draft
python3 -m math_miner graph .math-miner/odd-sum-draft
```

| 输入 | 填写方式 |
| --- | --- |
| `sources`、`nodes`、`targets` | 记录各文献路径。每个节点用文献 ID 和行号关联原文，写明陈述、推导、陈述依赖和证明依赖。把待补的数学问题记录到 `gaps`，有依赖的任务会显示为阻塞。 |
| `lean.toolchain`、`lean.foundation` | 固定 Lean 版本，并在基础文件中写入共用定义和导入。需要 Mathlib 时，可在 `lean.mathlib` 指定与工具链兼容的版本标签或提交。 |
| `lean.modules`、`lean.statement_check` | 可选。按模块名列出案例内的 Lean 文件，随项目编译并冻结。可另附一个导入 `Solution` 的 Lean 文件核对目标类型。复用第三方模块时，可用 `lean.module_license` 随运行复制许可证。 |
| `lean.shared_modules` | 可选。将 `lean.modules` 中的模块名映射到同级案例目录名。准备运行时读取共用源码并冻结至新案例的模块路径，后续重放使用快照。 |
| `lean.target_contract` | 可选。指定 `file` 和 `statements`。可信 Lean 文件用 `def … : Prop := …` 写出目标命题，可导入 `Foundation`。以目标声明 ID 为键记录 `spec` 和 `scope`，范围可为 `exact`、`specialization` 或 `corollary`。特化与推论附上 `note`。签名准备与成品验收都会检查定义相等。 |
| `lean.declarations` | 将论文节点映射到一个或多个 theorem 声明。`coverage` 取 `reuse`、`bridge` 或 `new`。直接复用附上已有声明和 Lean 证明项，其他节点可在 `references` 记录检索线索。用 `requires` 添加超出论文依赖的 Lean 声明依赖。 |
| `lean.blocks` | 将待实现的声明分组。每条待实现声明属于一个任务，可附预估行数。程序根据两层依赖推导任务先后关系，并检查循环和重复归属。 |

```sh
python3 -m math_miner prepare path/to/case .math-miner/my-paper
python3 -m math_miner status .math-miner/my-paper
python3 -m math_miner claim .math-miner/my-paper worker-a
```

Worker 从返回的 `packet` 读取原文、数学推导、可用声明与目标签名，并参照 `proof.template.json` 写入 Lean 证明项。每个并行 Worker 用独立名称。重复用同一名称领取可以找回已有任务与令牌。把下面的任务 ID、令牌和文件路径换成实际值。

```sh
python3 -m math_miner submit .math-miner/my-paper BLOCK TOKEN proof.json
python3 -m math_miner verify .math-miner/my-paper
```

提交失败时可用同一令牌修改后再提交，诊断可通过 `status` 查看。暂停处理时，可以用 `release RUN BLOCK TOKEN --note '原因'` 将任务放回队列。论文或共享签名有修订时，用更新后的案例启动新运行，保留旧运行的证据和状态。

任务包的 `README.md` 展开当前节点、目标签名和最近的上游声明。传递依赖、下游和原文摘记放在同目录的 `context.md`。

```sh
python3 -m math_miner history .math-miner/my-paper --block BLOCK
python3 -m math_miner prepare path/to/revised-case .math-miner/my-paper-v2
python3 -m math_miner carry .math-miner/my-paper-v2 .math-miner/my-paper
```

`history` 保留每次提交的结果、关联论文节点与 Lean 检查时间。状态中的 `elapsed_seconds` 仍是成功任务从认领到验收的总时长。外部 Worker 可用历史记录中的认领、提交和完成时间定位重试间隔。

`carry` 会检查两个运行的 Lean 环境、声明签名、证明依赖，以及旧运行是否已有该证明。符合条件的证明经新运行的 Lean 检查后进入已验收状态。输出标明未通过、存在数学缺口、签名或依赖变化以及等待上游的任务。旧运行继续保留其冻结输入和验收记录。

`graph CASE` 将论文依赖渲染为 Mermaid Markdown。`replay RUN PROOFS_DIR` 依次领取任务、提交目录里以任务 ID 命名的证明 JSON，再执行验收。准备 Mathlib 案例时，`--reuse-dependencies LAKE_PROJECT` 可复制匹配的现有依赖构建。

`verify` 在本地编译所有交付声明并审计传递公理。发布级检查可在支持 Comparator 的工具链与平台上运行 `verify RUN --comparator`，它复用生成的 `comparator.json` 和冻结的 `Challenge.lean`。本地模式读取由操作者审核的 Lean 输入和 Worker 证明项。新论文的公式提取、模型调用与 Lean LSP 实时交互目前可由外部工具负责，命令行通过案例文件、任务包和证明项 JSON 与它们交接。 [Lean 验证手册](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) · [Lean LSP MCP](https://github.com/oOo0oOo/lean-lsp-mcp)

运行框架的回归检查使用 `python3 -m unittest discover -s tests -v`。

## 项目思路

原论文提供证明路线。项目先把作者的论证还原成明确的数学依赖关系，补出省略的前提和推导，再用 Mathlib 与已有 Lean 项目决定如何表示这些对象、复用哪些结果、需要实现哪些新引理。最后才把准备好的证明任务交给 Worker。

这个设计把**数学理解、接口设计、代码生成**在时间和上下文上解耦。时间上，先说明为什么结论成立，再确定它在 Lean 里的签名，最后实现证明体。上下文上，阅读和推理的成果写入证明图、缺口工单和任务包。后续 Worker 通过这些材料接手，一个长会话里的数学推导无需随每次代码修改反复载入。多 Agent 用于分段阅读和并行实现，由阶段产物约束任务边界。

## 迭代过程

| 尝试 | 当时的做法 | 观察到的问题 |
| --- | --- | --- |
| 直接交给 Codex | 把论文和目标命题放进一个会话，要求沿原论文完成 Lean 证明。项目笔记记录了 Erdős #732 的形式化。 | 较难的定理常牵涉尚未形式化的数学表示和上游定理。单个会话同时处理数学推导、Lean 接口和 tactic 调试，可能持续消耗 token 却很少推进主证明链。 |
| 第一代 Task Queue | 受 Sylvester 启发，由一个 session 沿论文把定理拆成尽量独立的 lemma 和文件，再由五个 session 并行领任务。困难任务在放弃前尝试细拆并放回队列。 | 多个 session 会争抢同一任务，也会因依赖关系改到同一批文件。提示词要求立即出队，仍不足以处理共享依赖和写入冲突。早期汇报记录了 #448 和 #745 长时间卡住。 |
| 按角色组织多 Agent | 汇报记录了用 OpenCode 的 subagent 机制改进调度的尝试。另一份笔记描述了 A/B/C 分工，分别负责协调与 lemma 设计、中层证明拆分、底层 Lean 实现。 | 按角色分工后，交接与 Lean 相关事务仍占用大量 token。长对话压缩后可能丢掉关键约束，简单子目标推进较多，遇到真正的数学缺口或库缺失时却容易停住。接口也可能因各会话的局部决策而重复或难以对齐。 |
| 分阶段、有产物的工作流 | 先用论文建立数学证明图，再检索复用并统一接口，最后由编排器派发自包含的证明任务。 | 框架把数学缺口、库覆盖、接口对齐和证明实现变成可以分别处理的问题。Stage 7 的运行情况可用 MathMiner Ops 观察。 |

早期形式化实践还包括 Erdős #224。项目笔记提到，这类工作需要人工介入来推进模型证明。后续迭代承接了其中的经验，把关键数学决策前移，并给每项决策留下可检查的依据。

## 核心技术

### 两次拆分，分别解决数学依赖和实现工作量

**第一次拆分在 Stage 2 形成数学证明图。** 节点包括定义、引理、定理、外部结果，以及必须补出的中间论证。每个节点关联论文编号或段落，记录前提、结论和推导过程。引用关系要落实到实际使用的地方。**陈述依赖**表示读懂或写出命题需要什么定义，**证明依赖**表示证明它实际要调用哪些结果。这样主定理的签名可以先确定，证明则沿依赖顺序逐步接通。

**第二次拆分在 Stage 5 形成可派发的 Lean 任务。** 此时已经知道库里的覆盖程度和接口选择，才有依据决定工作粒度。同一个论文引理可能已经能直接引用，可能只差一个桥接引理，也可能需要拆出多个可独立验证的数学步骤。若几个节点只剩同一组接口适配，可以合并。若一个中间结论有独立推导、会被多处复用，或者会阻塞多个下游节点，可以把它单独列出。只服务于单个证明的辅助引理可以留在其文件内。

工作量同时看数学复杂度、自然语言证明的细节是否齐全、Lean 实现难度和预估代码规模。每个任务包放在一个目录中，包含**原文定位、完整的局部证法、目标 Lean 签名、可导入的上游接口、下游要使用的声明、可复用代码或参考结果**。这个目录应给 Worker 提供完成节点所需的上下文。

### 用库覆盖决定还需要证明什么

| 覆盖情况 | 处理方式 |
| --- | --- |
| 已有 Lean 声明完整覆盖 | 核对对象类型、前提与结论，直接引用并记录对应声明。 |
| 已有相近定理或另一种表示 | 优先考虑用等价性、特化或桥接引理接入。也可以借用已有 proof 的思路。 |
| 只有论文中的结果，或现有库缺少关键接口 | 查找相关专题仓库和文献，补齐来源与前提，然后为缺失部分设计定义或新增引理。 |

统一接口时，先选可复用的对象表示，再写出能类型检查的定义和声明。每个假设要能从原文、上下文或上游推导得到。核对重点包括量词顺序、对象类型、变量依赖关系、边界条件，以及结论的强度。阶段性的 `sorry` 只占据待填的证明体，方便在统一接口上继续规划和实现。

### 按依赖调度，集中生成和诊断

编排器按证明依赖派发，Worker 一次处理一个任务。节点完成并交回结果后，编排器可压缩上下文，再交给该 Worker 一个相关任务。工作最小单位是有明确边界的证明任务，协作靠共享的声明与依赖。

由第一代队列的问题推导出两条调度约定。任务领取和写入范围由编排器统一管理，同一任务同一时刻只有一个写入者。已经类型检查的接口与已经验收的证明记录为两个状态，避免下游把含证明占位的上游声明当作完成结果。若发现新的数学缺口或共享接口问题，回到相应阶段更新材料，再继续派发受影响的节点。

## 从论文到 Lean 的工作流

```mermaid
flowchart TD
    S0["Stage 0 · 收集论文与引用"] --> S1["Stage 1 · 分块阅读，登记缺口"]
    S1 --> S2["Stage 2 · 补齐推导，形成证明图"]
    S2 -. 需要补充文献 .-> S0
    S2 --> S3["Stage 3 · 调查 Lean 库覆盖"]
    S3 --> S4["Stage 4 · 统一定义与声明"]
    S4 --> S5["Stage 5 · 拆分并打包证明任务"]
    S5 --> S7["Stage 7 · 并行实现与局部诊断"]
    S7 --> S8["Stage 8 · 整库构建与验收"]
```

阶段沿用原方案的历史编号。

| 阶段 | 做法 | 产物 |
| --- | --- | --- |
| **Stage 0 · 资料收集** | 收集主论文和完成目标证明所需的引用。做低成本记录和文本提取，按需 OCR。 | 带出处的论文与引用材料。 |
| **Stage 1 · 数学阅读** | 多 Agent 流式分块阅读，提取前提、结论和推导，判断与主定理的相关性。标记量词、渐近界所依赖的变量、文字跳步及潜在形式化缺口。给每块评估难度，决定后续需要展开到什么深度。当前块输出后可由新 Agent 接手下一块。 | 阅读块、证明主链候选、缺口工单、难度评估。 |
| **Stage 2 · 补齐数学路线** | 逐项检查缺口。先试原文上下文和短推导，再查已收录文献和外部来源。需要新材料时回到 Stage 0。梳理引用结果如何应用，并重新评估节点难度。 | 数学证明图、补齐的自然语言推导、仍待解决的数学问题。 |
| **Stage 3 · 调查库覆盖** | 在 Mathlib 和相关公开 Lean 仓库查找定义、定理或相似证明，核对已有结果能覆盖论文证明的哪些步骤。 | 论文节点与已有 Lean 声明的对应关系、桥接项、待补项。 |
| **Stage 4 · 设计 Lean 接口** | 按可复用性统一表达，写出定义、lemma 签名和模块依赖。检查前提足够且贴合原文，尽量消除冗余封装。 | 可类型检查的 Lean 骨架，附证明占位与待证目标。 |
| **Stage 5 · 确定证明任务** | 结合数学图、库覆盖和接口设计评估每个节点。拆开独立的难点，合并紧密相关的适配，移除重复或与所选证明路线无关的工作项。 | 可独立交接的任务目录、执行依赖、预计实现难度。 |
| **Stage 7 · 生成与修正** | 编排器并行派发。Worker 按 A/B/C 三个环节处理每个块，局部验证后交回成果。 | 通过局部检查的 Lean 模块，或带诊断信息的阻塞项。 |
| **Stage 8 · 项目验收** | 汇总证明，完整构建 Lean 项目，并对照可信的目标声明运行 Comparator。 | 可发布的 Lean 工程、定理与原文的对应关系及验收结果。 |

### Stage 7 的 A/B/C 循环

1. **Phase A · 理解与计划。** Worker 读取任务包、精简的 Lean 4 Skill 指南和 Lean LSP 信息，弄清局部数学推导、可调用声明以及如何把各步写进同一个模块。
2. **Phase B · 批量写入。** 按完整计划一次写出一份证明文件。图中采用约 **500 行**作为 `block_scale` 的参考量级。具体规模取决于上游数学指引有多细、复用能够覆盖多少工作，以及模型稳定生成长代码的能力。
3. **Phase C · 汇总诊断与修复。** 用整合 Lean LSP 的诊断工具集中收集证明缺口和错误，批量修改能局部修复的问题。若发现数学路线需要重新分析，回到 Phase A。局部迭代主要依靠 LSP，减少反复调用 Lake 做整库构建。

### Stage 8 的验收条件

- **原文一致。** 审核已形式化的目标及其关键定义，核对原文的假设、量词、结论和适用范围。形式化中补出的条件应留下来源或修订说明。
- **项目完整。** 在约定的 Lean 和 Mathlib 版本下执行整库构建，填完交付范围内的 `sorry`、`admit` 等证明占位。
- **目标证明可复核。** 用 Comparator 将列入验收的定理与独立保存的可信声明对照。目标及其传递证明依赖只使用验收配置允许的公理，并通过内核检查。 [Lean 参考手册：验证 Lean 证明](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) · [Lake 参考手册](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)

## 参考的 Lean 拆分实践

- **Lean Blueprint。** 用自然语言写定义、引理、定理和证明，用 `\uses` 记录陈述或证明用到的前置节点，用 `\lean` 指向对应的 Lean 声明。Math Miner 的 Stage 2 可以沿用这一思路组织数学蓝图，Stage 4 再补上声明映射。 [Lean Blueprint 文档](https://github.com/PatrickMassot/leanblueprint)
- **PFR 形式化。** 项目用图上的不同状态展示陈述已形式化、证明可以开始、证明已完成等进度。陶哲轩的实录展示了怎样从大定理追到“熵 Ruzsa 距离非负”，再找到它依赖的熵差公式。实录也记录了他们在写声明时发现原 LaTeX 漏写集合非空条件。这个案例同时提供了按依赖找任务、按原文核对接口的例子。 [PFR 证明蓝图](https://teorth.github.io/pfr/blueprint/) · [PFR 依赖图](https://teorth.github.io/pfr/blueprint/dep_graph_document.html) · [陶哲轩的形式化实录](https://terrytao.wordpress.com/2023/11/18/formalizing-the-proof-of-pfr-in-lean4-using-blueprint-a-short-tour/)
- **Paper2Lean。** 先从全文生成论文级依赖图，检查 Lean 陈述与原文是否一致，再按稳定的接口并行证明。它把只用于一个证明的辅助引理留在本地模块，为 Math Miner 的任务粒度提供了参照。 [Paper2Lean，见第 3.2–3.3 节](https://arxiv.org/abs/2611.26272)
- **Loogle。** `lookup` 使用它按名字或 Lean 类型模式找候选声明。检索服务使用自己的库版本，复用结论仍在案例固定的 Lean 环境中编译和验收。 [Loogle 文档](https://github.com/nomeata/loogle)
- **PaperFormalizer。** 原文存在多种读法，或修正会改变结论时，保留待审事项交由作者判断。Math Miner 的 `gaps` 记录这类问题和受影响的依赖，案例修订后可以重新生成任务。 [PaperFormalizer](https://arxiv.org/abs/2610.31810)

## 实验记录与 MathMiner Ops

项目报告记录了早期完成的 Erdős #732，以及朴素方案中长期卡住的 #448 和 #745。后续报告写到，框架开发期间完成了 #448 和 #745 的形式化。这两题是检验流程能否跑通较长证明链的早期案例。照片遮挡了实验段落中的详细开销，现有材料可用于整理完成情况，无法据此计算具体加速倍数或 token 节省比例。

MathMiner Ops 的 **Block Watch** 已展示 Stage 7 的 Worker × Block 视图。任务卡可以查看状态、耗时和 token 用量，用来分析哪个块较昂贵、编排是否卡在少数节点，以及调整任务大小后的表现。原方案计划把 Stage 0–5 的观测也纳入 Ops，使数学准备、接口设计和代码实现的成本能放在同一次实验里衡量。

沿用报告提出的控制变量调优思路，可以在同一题目、模型与 Lean 环境下分别改变数学指引的细节程度或 `block_scale`，记录完成目标所需的总耗时、token 和返工，再以相同的 Stage 8 验收结果比较。前置准备也计入总成本，这样才能判断它实际减少了多少后续实现开销。

## 长期证明路线

以半年为规划窗口，按下面的里程碑推进，月份是粗略估计。先让同一批有限几何和计数引理在第二道题里被实际复用，再用解析数论和随机图检验工作流能否处理更长的依赖链。主线选用已有文献证明的结果，每个案例都标明原文结论、复用代码和本项目需要补证的部分。

### 第 1 个月 · #732 的上界和双边计数

已按 Alon 原稿第 3 节证明对每个 $n\ge2$ 有 $F(n)\le\exp(21\sqrt n\log n)$，并与已有下界合成 $F(n)=\exp(\Theta(\sqrt n\log n))$。完成条件仍包括用具备 Comparator 的工具链独立复跑，作为发布验收。 [Alon 原稿第 3 节](https://web.math.princeton.edu/~nalon/PDFS/remark191.pdf#page=4) · [本项目 #732 案例](examples/erdos-732/README.md) · [Lean 验证手册](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

### 第 1–2 个月 · #664 部分设计的击中集反例

案例包含 $c=2/5$ 时逐 $K$ 的固定常数反例和 Alon 定理 2.1 的显式对数下界。对所有充分大的素数幂阶 $q$，取 $n=q^2+q+1$，每个击中全部块的集合都与某个块相交至少 $(1/10)\log_2 n$ 个点。证明沿用射影平面与独立逐线取样，并控制随 $n$ 增长的候选击中集数量。 [本项目 #664 案例](examples/erdos-664/README.md) · [Alon 原稿 Theorem 2.1](https://web.math.princeton.edu/~nalon/PDFS/remark191.pdf#page=2) · [Formal Conjectures 题面](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/664.lean)

### 第 2–3 个月 · #733 平面直线大小列表的上界

已完成 [#733 的 Lean 验收](examples/erdos-733/README.md)。对所有 $n\ge1$，线相容非降列表总数严格小于 $2^{C\sqrt n}$。同时证明了所有自然数上的集合有限性与 $\exp(D\sqrt n)$ 上界。几何端以交叉数方法证明两段富点直线界，计数端用补位编码保留桶长度与重数。原题另问的归一化极限未纳入本次目标。 [Szemerédi–Trotter 原论文](https://doi.org/10.1007/BF02579194) · [Formal Conjectures 题面](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/733.lean) · [已有 Lean 证明](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos733.lean#L41)

### 第 3–4 个月 · #448 二进区间中的因子分布

已完成 [#448 的 Lean 验收](examples/erdos-448/README.md)。对同一个正阈值，每个自然数前缀中满足 $\tau^+(n)<\varepsilon\tau(n)$ 的比例都不超过 $1/2$。同时验证了原文 C4 的否定、Erdős–Tenenbaum 定理 1 与 Hall–Tenenbaum 的 $O(\varepsilon\log(2/\varepsilon))$ 上界。后续若推进上密度的双边对数渐近，需补齐匹配的下界。 [Erdős–Tenenbaum 1981，Théorème 1](https://numdam.org/articles/10.5802/aif.815/) · [Hall–Tenenbaum《Divisors》§4.6](https://doi.org/10.1017/CBO9780511566004) · [SpringSense Lean 工程](https://github.com/SpringSense-Innovation-Institute/ai-for-math-lean/tree/main/erdos-problems/erdos448) · [Uyar 的 Lean 源码和说明](https://aliuyar.dev/math/hall-tenenbaum-erdos-448-lean4/)

### 第 4–6 个月 · #745 临界随机图的第二大分量

先验收精确的 $G(n,1/n)$ 题面。对每个误差容限 $\varepsilon>0$，找只依赖于 $\varepsilon$ 的正数 $c,C$，使充分大时第二大分量大小落在 $[cn^{2/3},Cn^{2/3}]$ 的概率至少为 $1-\varepsilon$。Aldous 的临界窗口极限定理给出数学来源，`plby` 的 `CriticalLower`、`CriticalUpper` 等模块给出直接证明的重放基线。随后研究可独立复用的模型转换定理：对 $G(n,p)$ 按总边数条件化得到 $G(n,M)$，再补齐边数集中和临界窗口内的统一概率估计，从而对接 SpringSense 的固定边数五区间结果。超临界对数界作为独立目标记录。 [Aldous 1997，Corollary 2](https://doi.org/10.1214/aop/1024404421) · [Formal Conjectures 题面](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/745.lean) · [直接 Lean 证明](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos745.lean) · [SpringSense 固定边数模型](https://github.com/SpringSense-Innovation-Institute/ai-for-math-lean/tree/main/erdos-problems/erdos745)

### 每轮产物与进入下一轮的条件

- 原文用页码和定理编号定位，待补的数学步骤登记为缺口。先让论文依赖图在 Lean 签名尚未拟定时也能独立生成，并标出陈述依赖、证明依赖和原文之外的推导。
- 复用记录写到具体定理名、原仓库提交和许可证。Mathlib 文档和 Loogle 用于找候选，在案例固定的版本里确认签名及公理依赖。 [Mathlib 文档](https://leanprover-community.github.io/mathlib4_docs/) · [Loogle](https://loogle.lean-lang.org/)
- 完成条件是目标类型与原文核对、可从空运行目录重放、通过内核检查及传递公理审计。对外发布前，再做独立 `Challenge.lean` 与 Comparator 验收。若一项上游估计仍缺完整证明，就保留为阻塞项，先交付可独立验收的辅助定理。 [Lean 验证手册](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

## 图片索引

| 图片 | 对应内容 |
| --- | --- |
| `IMG_1923.HEIC` | 第一代 Task Queue、并行 session、任务再拆分和早期结果。 |
| `IMG_1924.HEIC` | 任务争抢、共享文件、上下文退化、简单任务偏多以及遇阻后的复盘。 |
| `IMG_1925.HEIC` | 早期形式化实践、单会话与 A/B/C 角色试验、三部分解耦。 |
| `IMG_1926.HEIC` | Stage 0–2 的论文收集、分块阅读、缺口处理和数学证明图。 |
| `IMG_1927.HEIC` | Stage 3–5 的库覆盖调查、Lean 接口和任务粒度。 |
| `IMG_1928.HEIC` | Stage 7 的 Worker A/B/C 循环、`block_scale`、Stage 8 验收。 |
| `IMG_1929.HEIC` | MathMiner Ops 的 Block Watch、观测扩展计划和 #448、#745 的实验记录。 |
