# Erdős #733 · 线相容序列的计数上界

在实平面上取 $n$ 个不同的点，任选一组不同的直线，每条至少经过其中两点。将各线上的点数按非降顺序排列。记 $d(n)$ 为遍历所有点集与选线后得到的不同列表总数。三个点构成三角形时，选两条边得到 $[2,2]$。换一组选线仍会得到同一个列表，两次出现的 $2$ 都要保留。

**已通过 Lean 验收。** 序列集合有限，且对每个 $n\ge1$，有

$$
d(n)<2^{C\sqrt n}.
$$

这个结论对应 [Szemerédi–Trotter 原文定理 4，第 390–391 页](https://trotter.math.gatech.edu/papers/38.pdf#page=10)。同时给出对全部自然数成立的 $d(n)\le\exp(D\sqrt n)$，包括 $n=0$。[Formal Conjectures 的主命题](https://github.com/google-deepmind/formal-conjectures/blob/e5c3d815c566211ed6790b47b921ca8b11902c9b/FormalConjectures/ErdosProblems/733.lean) 允许任选直线。要求取全部确定直线时，所得列表构成子集，上界同样适用。本次未处理归一化对数的极限问题。

[当前证明依赖图](PROOF_GRAPH.md) · [五节点原稿](draft/PROOF_GRAPH.md) · [原文摘记](source.txt) · [形式化推导](formalization.txt) · [独立验收命题](target-spec.lean)

后续的[全直线计数案例](../erdos-733-lower/README.md)复用了这里的上界，给出原文公式 (2) 的构造下界、两种版本的双边估计以及归一化对数的上下极限界。

## 三处缺口如何补齐

### 1. 从平面几何得到两段富点界

记 $R_k(P)$ 为至少经过点集 $P$ 中 $k$ 个点的全体直线，$n=|P|$，$k\ge2$。每条线由一对不同的点确定，故 $R_k(P)$ 有限。对其中任意 $t$ 条直线，证明得到

$$
\begin{aligned}
k^2\le n &\implies k^3t\le2304n^2,\\
n\le k^2 &\implies kt\le2304n.
\end{aligned}
$$

第一行给出 [原文定理 2，第 389 页](https://trotter.math.gatech.edu/papers/38.pdf#page=9) 的数量级。把系数增至 2305 即得原文所用的严格界。点对计数本身只给出 $t\binom{k}{2}\le\binom n2$。例如 $k$ 与 $\sqrt n$ 同阶时，这个估计仍允许 $O(n)$ 条线，不能提供计数所需的 $O(\sqrt n)$ 界。

原文从定理 1 的关联数估计推出定理 2。本案例采用已有 Lean 交叉数证明得到所需的几何结论，并在 $k^2=n$ 处分段。对每条线，将其上相邻配置点用线段连接。边数 $m\ge(k-1)t$，每对不同直线至多贡献一对内部相交的线段，有序交叉对总数至多为 $t^2$。

- 若 $n\ge4$ 且 $m\ge12n$，抽样交叉不等式给出 $m^3\le288n^2t^2$。由 $kt\le2m$，当 $t>0$ 时可约去 $t^2$，得到 $k^3t\le2304n^2$。
- 若 $m<12n$，则 $kt\le24n$。另行处理空族与 $n<4$ 的情形。
- 将两种结论各自按 $k^2$ 与 $n$ 的大小化简。Lean 用自然数乘法保留界，在形成桶容量时才做整数除法。

欧氏直线用非空、方向空间维数为 1 的实仿射子空间表示。先证投影到仿射子空间保持族的基数，过滤点集的基数等于相交集合的 `ncard`。对全部富点直线和过滤后的桶分别应用同一个族界。见 [几何证明](proofs/rich-dichotomy.json)、[点线接口](proofs/rich-lines.json) 与 [桶容量](proofs/bucket-cap.json)。

### 2. 同时编码桶长度与重数

令 $b=\lfloor\log_2 n\rfloor$，在 Lean 中用 `Nat.log2`，约定零的桶数为零。取 $0\le i<b$，令 $q_i=2^{i+1}$。点数 $x\in[2,n]$ 所在的半开区间为 $[q_i,2q_i)$，其中 $i=\lfloor\log_2 x\rfloor-1$。对一般正整数 $A$ 定义

$$
c_i =
\begin{cases}
\lfloor A n^2/q_i^3\rfloor & q_i^2\le n,\\
\lfloor A n/q_i\rfloor & q_i^2>n.
\end{cases}
$$

取 $A=2304$ 时，富点界保证每桶最多有 $c_i$ 项。[原文第 391 页](https://trotter.math.gatech.edu/papers/38.pdf#page=11) 先计总长度与各桶长度，再计桶内列表。这里把每个值改写为偏移 $x-q_i$，用额外标签 $q_i$ 填满剩余位置。例如桶 $[4,8)$ 的容量为 5 时，列表 $[4,4,7]$ 编成多重集 $\{0,0,3,4,4\}$。删去两个标签 4，再给剩下的元素加 4，即可恢复该桶的全部值与长度。

每桶由 $q_i+1$ 种符号组成的定长多重集表示。删除填充后恢复各值重数，由非降性恢复唯一列表。单射给出集合有限性，并由带重复组合数公式得到

$$
d(n)\le\prod_{0\le i<b}\binom{q_i+c_i}{c_i}.
$$

桶内长度均已包含在这个乘积中。$n=0,1$ 时空乘积为 1，[单独的 Lean 边界检查](statement-check.lean) 还证明了这两种情况下恰好只有空列表。[编码与单桶计数](proofs/bucket-encoding.json) · [兼容列表的单射和有限性](proofs/profile-count.json)

### 3. 估计组合数乘积

单个桶写作 $q=q_i,c=c_i$。$c=0$ 时贡献为 1。否则用 $\binom Nr\le(eN/r)^r$ 和 $\ln x\le x^\varepsilon/\varepsilon$，将单桶贡献写成至多 $\exp(g_i)$。

| 范围 | 组合数所选项与幂次 | $g_i$ 的上界 |
| --- | --- | --- |
| $q^2\le n$ | $r=q,\ \varepsilon=1/8$ | $8(e(A+1))^{1/8}n^{1/4}\sqrt q$ |
| $q^2>n$ | $r=c,\ \varepsilon=1/4$ | $4A(3e)^{1/4}n^{3/4}/\sqrt q$ |

低段使用 $(q+c)q^3\le(A+1)n^2$。高段正容量满足 $An<(c+1)q\le2cq$，故 $(q+c)/c\le3q^2/n$，取整不会破坏估计。由于相邻尺度的平方根之比为 $\sqrt2\ge4/3$，低段的 $\sqrt q$ 之和至多为 $4n^{1/4}$，高段的 $1/\sqrt q$ 之和在 $n>0$ 时至多为 $4n^{-1/4}$。因此可取

$$
D(A)=32(e(A+1))^{1/8}+16A(3e)^{1/4},\qquad
D=D(2304),\qquad C=\frac{D+1}{\ln 2}.
$$

先得到 $\sum_i g_i\le D\sqrt n$。当 $n\ge1$ 时 $\sqrt n>0$，加一后换底得到严格上界。常数只用于给出有效证明，未做最优化。[逐桶指数](proofs/binomial-exponent.json) · [低段与高段](proofs/bucket-envelope.json) · [两段几何和](proofs/geometric-sums.json) · [乘积界](proofs/bucket-product.json) · [总装证明](proofs/line-profile-upper.json)

## Lean 证明来源与复用范围

| 文件 | 来源及本地改动 |
| --- | --- |
| [Drawings.lean](Miner733/Drawings.lean) | 从 [open-math-agents 的几何证明](https://github.com/lefttosolve2/open-math-agents/blob/e7541890d7c761fb113ac998c06a319bbdd1c19a/proofs/mo-297505.lean) 选取平面边界、交叉引理及线段链。原贡献者 @peyton-thalman，几何部分沿用 @JaviSoto 的工作。移植到 Lean 4.30 时适配了 `SimpleGraph.symm`。将上游 `OMA.ST105.rich` 改成保留稠密和稀疏两分支的任务。 |
| [Profiles.lean](Miner733/Profiles.lean) | 取自 [plby 的 Defs 与 Counting](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos733)。展开一维条件，保留多重集编码。参考 Encoding 和 BucketBounds，将坐标数从 $n$ 收紧为 `Nat.log2 n`，改用 Lean 4.30 的 `Sym.card_sym_eq_choose`。 |
| [Estimates.lean](Miner733/Estimates.lean) | 选取 [Analytic](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos733/Analytic.lean) 与 [AnalyticAlt](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos733/AnalyticAlt.lean) 中的整数容量、Stirling 界与几何级数辅助引理。逐桶估计、分段求和及组合数乘积证明改编为独立的重放任务。 |
| [target-spec.lean](target-spec.lean) | 只导入 Mathlib，独立定义平面、直线、每条线上的点数和可行列表集合。三个目标均校验定义相等。来源、改动和许可见 [LICENSE.upstream](LICENSE.upstream)。 |

## 复现与验收

在项目根目录运行以下命令。使用新的运行目录，保留已有回执。若本机没有 #664 的依赖缓存，可省略准备命令中的 `--reuse-dependencies` 及后面的路径，由 Lake 获取锁定依赖。

~~~sh
python3 -m math_miner plan examples/erdos-733
python3 -m math_miner graph examples/erdos-733
python3 -m math_miner prepare examples/erdos-733 .math-miner/erdos-733-replay \
  --reuse-dependencies .math-miner/erdos-664-log-verified/lean
python3 -m math_miner replay .math-miner/erdos-733-replay examples/erdos-733/proofs
python3 -m math_miner history .math-miner/erdos-733-replay
(cd .math-miner/erdos-733-replay/lean && lake env leanchecker --verbose Miner733 Foundation Reuse TargetSpec Solution)
~~~

本次使用 Lean 4.30.0，Mathlib 固定为 `c5ea00351c28e24afc9f0f84379aa41082b1188f`。17 个数学节点映射到 23 条声明，其中 1 条在准备阶段直接复用，22 个证明项分为 10 个任务。其中 14 个证明项标为适配，8 个标为新增。已有论文与公开形式化为本案例提供了数学方法和证明源码。

| 验收目标 | Lean 声明 |
| --- | --- |
| 全体富点直线的有限性与两段界 | `Miner733.all_rich_lines` |
| 所有自然数上的指数上界与有限性 | `Miner733.erdos_733` |
| 正整数上的严格二进制上界与有限性 | `Miner733.line_profile_upper` |

本地运行目录为 `.math-miner/erdos-733-verified/`。[最终 Lean 文件](../../verified/erdos-733/Solution.lean) 和 [验收回执](../../verified/erdos-733/receipt.json) 均由 Math Miner 生成。仓库保留了这两份文件的副本。完整运行目录由 Git 忽略，可按上面的命令重建。

三个目标均通过 Lean 内核、传递公理审计、题面对齐及附加检查，所用公理仅为 `propext`、`Classical.choice` 和 `Quot.sound`。另用 `leanchecker` 按模块重放本案例的七个编译产物。该检查沿用 Lean 内核和导入环境，未运行 Comparator。冻结接口 `Challenge.lean` 的占位符只用于定义待证题面，`Solution.lean` 不导入它。
