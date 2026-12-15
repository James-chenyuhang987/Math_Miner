# Erdős #732 · 块相容序列的双边计数估计

设 $F(n)$ 为可由 $n$ 点两两平衡设计实现的非增块大小列表数。每块至少两点，每对不同点恰被一个块覆盖，每种列表计一次。案例沿用 Ding 的 `Set.ncard` 表示，验证原题的计数下界与 Alon 给出的同阶上界。对所有 $n\ge2$ 有 $F(n)\le\exp(21\sqrt n\log n)$，并存在绝对常数 $c>0$，使充分大的 $n$ 有 $F(n)\ge\exp(c\sqrt n\log n)$。原题另有刻画块相容性的提问，Formal Conjectures 将两部分分别列为 `parts.i` 和 `parts.ii`。 [Erdős #732](https://www.erdosproblems.com/732) · [Formal Conjectures 题面](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/732.lean)

[后续案例](../erdos-732-sharp/README.md)复用本案例的射影平面下界与扩点单调性，确定了 $\log F(n)/(\sqrt n\log n)$ 的极限为 $1/2$。

## 原始论文与数学拆分

Noga Alon 的 [原稿](https://web.math.princeton.edu/~nalon/PDFS/remark191.pdf) 在 PDF 第 1 页提出 Problem 1.2，在第 3 页给出 Theorem 2.3。出版版本为 *Problems and Results in Extremal Combinatorics–V*，第 4 节的 Problem 4.2 和 Theorem 4.5。原稿证明首句写阶 $q+1$，而同页给定点数 $q^2+q+1$、线大小 $q+1$。出版版本写阶 $q$，本案例采用出版版本的阶数。 [作者版章节](https://web.math.princeton.edu/~nalon/PDFS/sum280.pdf) · [出版信息](https://doi.org/10.1007/978-3-032-18810-6_2)

### 下界

1. **射影平面与补块。** 当 $q$ 是素数幂，令 $N=q^2+q+1$。在阶 $q$ 的射影平面上，把每条线缩到指定大小 $x_i\in[3,q+1]$，再把该线未覆盖的点对逐一补成二元块。每对异点只落在一条射影线上，由此得到完整设计。
2. **前缀计数与注入。** 前 $N$ 项的选择等价于 $q-1$ 类大小的重数之和为 $N$，共有 $\binom{N+q-2}{q-2}$ 种。每种前缀扩成一个块相容列表，取前 $N$ 项能恢复原前缀，给出 $F(N)$ 的精确组合数下界。
3. **推广到所有充分大的 $n$。** 加新点并补上涉及新点的二元块，可将旧列表单射到新列表。Bertrand 公设给出一个与 $\sqrt n$ 同阶、且 $q^2+q+1\le n$ 的素数。用组合数下界和点数单调性完成不等式。这个推广在原稿的定理陈述中省略，本案例让证明图显式记录它。 [推广说明](https://erdosproblems.ai/wiki/problems/set_systems/E0732/claims/2024_08_03_alon)

### 上界

沿 Alon 原稿第 3 节，将大块个数和列表计数分别证明。形式化采用整数尺度 $s=\lfloor\sqrt n\rfloor+1$ 和已有的块数界 $n^2$，使取整和边界情况能用同一个不等式处理。 [Alon 原稿第 3 节，PDF 第 4–5 页](https://web.math.princeton.edu/~nalon/PDFS/remark191.pdf#page=4)

1. **控制大块。** 两块至多共享一点。逐块加入一个 $k$ 块子族，每一步的重复点至多为已有块数，所以基数和至多为并集基数加 $k^2$。如果有 $s$ 个块的大小都超过 $2s$，基数和就超过 $2s^2$，但也至多是 $n+s^2<2s^2$。
2. **有限编码。** 一张重数表记录尺寸 $0,\ldots,2s$，再记录原列表前 $s$ 项及缺失位置。已知大尺寸都在这段前缀里，由两段信息可恢复每个尺寸的重数，非增顺序再唯一确定列表。这里用函数空间进行上界计数，得到 $(n^2+1)^{2s+1}(n+2)^s$。
3. **指数估计和拼接。** 当 $n\ge2$，将两个底数统一控制为 $n^3$，并用 $3s+1\le7\sqrt n$ 得到上界常数 $21$。最后将这个上界与已有下界的最终成立区间取交，得到双边估计。

### 任务图

[证明依赖图](PROOF_GRAPH.md) 与 [案例输入](case.json) 分别记录图示与可执行数据。图沿用 Lean Blueprint/PFR 的做法，分别标出声明所需的定义和证明所需的上游结果。23 个论文节点映射到 20 条 Lean 声明。准备时检查 8 条复用声明，Stage 7 运行 9 个证明块，其中 5 个负责上界和双边结论。 [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint) · [PFR 依赖图](https://teorth.github.io/pfr/blueprint/dep_graph_document.html)

| 任务 | 交付 |
| --- | --- |
| `injection` | 截去二元块后缀可恢复原前缀，因此构造在合法前缀上是单射。 |
| `asymptotic-bridge` | 拼接素数选择与组合数估计，给出可用的绝对常数 $1/4096$ 和尾区间。 |
| `exact-bound` | 合并平面存在性、补块、前缀计数、单射及有限性，证得精确组合数下界。 |
| `erdos-732` | 用 $N\le n$ 时的单调性把精确下界转移到任意充分大的 $n$。 |
| `large-blocks` | 证得两块的交集界、并集估计，以及所有大块都出现在短前缀里。 |
| `encode-profiles` | 用小块重数和短前缀给整个列表做单射编码，并计算编码空间的基数。 |
| `upper-exponent` | 将组合基数界转成显式的指数上界。 |
| `upper-bound` | 对任何 $n\ge2$ 得到 $F(n)\le\exp(21\sqrt n\log n)$。 |
| `two-sided` | 组合已有下界和新上界，证明充分大 $n$ 的双边估计。 |

## Lean 复用与复现

`LeanProject/` 中的模块来自 Jingxuan Ding / SpringSense Innovation Institute 的 MIT 形式化。公共发布固定到提交 `c8c4bbbd13024e4ed45a0548c75c64664501e067`。本案例将该提交附带的 `source-port.diff` 反向应用到所需模块，恢复发布前的源文件，核对每个文件与上游 `original_sha256` 相同，再在本机的 Lean 4.30.0 和 Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f` 上编译。案例只导入基础、构造、计数、渐近估计及单调性模块。最终组装在 [证明项目录](proofs/) 中逐项提交。 [上游形式化](https://github.com/SpringSense-Innovation-Institute/ai-for-math-lean/tree/c8c4bbbd13024e4ed45a0548c75c64664501e067/erdos-problems/erdos732) · [上游许可证](LICENSE.upstream)

从 Math Miner 项目根目录运行：

```sh
python3 -m math_miner graph examples/erdos-732
python3 -m math_miner prepare examples/erdos-732 .math-miner/erdos-732-new
python3 -m math_miner replay .math-miner/erdos-732-new examples/erdos-732/proofs
```

如果本机有已构建、且 Lean 与 Mathlib 均匹配的 Lake 项目，可在 `prepare` 末尾加 `--reuse-dependencies /path/to/lake-project`。它将依赖复制到新运行目录，再构建本案例的 Lean 模块。[独立类型检查](statement-check.lean) 写出有限阶下界、原题计数下界、显式上界与双边估计，分别用生成的 Lean 声明提供证明。

从新的运行目录复跑了全部 9 个任务。`MathMinerErdos732.exact_lower_bound`、`MathMinerErdos732.answer`、`MathMinerErdos732.upper_bound` 和 `MathMinerErdos732.two_sided` 均通过验收。`verify` 将验收方法和文件摘要写到运行目录下的 `verification-lean-kernel-and-axiom-audit.json`。本案例固定的 Lean 4.30.0 没有 Lake Comparator，验收使用本地 Lean 内核、声明类型核对与传递公理审计。

## 这次案例补出的框架能力

| 观察 | 对框架的改动 |
| --- | --- |
| 射影几何、设计构造和渐近估计来自不同的 Lean 文件，单个 Foundation 文件无法承载这些已有模块。 | 支持 `lean.modules`，保留模块名和目录，并将模块纳入输入快照。 |
| 固定的新工具链下载受阻，本机已有兼容的 Mathlib 构建才使实跑可继续。 | 支持从版本匹配的 Lake 项目复制依赖，原项目可继续独立使用。 |
| 只有生成的 theorem 签名容易漏核对原题量词，或把有限阶下界当成全部答案。 | 支持附加 `lean.statement_check`，检查单独写下的目标类型，并记录检查文件摘要。 |
| 复核大型案例时，人工逐次领题和提交成本高。 | 新增 `graph` 与 `replay`。后者继续使用正常领题、提交和验收入口。 |

后续优先补两处。一是让论文依赖图在 Lean 签名尚未拟定时独立输出，并给原文引用增加页码和定理编号字段。二是把公开 Lean 包的版本匹配与独立环境下的 Comparator 验收接进同一个工作流。
