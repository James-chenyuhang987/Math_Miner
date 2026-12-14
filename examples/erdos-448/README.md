# Erdős #448 · 因子分布与零密度例外集

**结论为否。** 记 $\tau(n)$ 为正因子数，$\tau^+(n)$ 为含有至少一个正因子的二进区间 $[2^k,2^{k+1})$ 的个数。存在同一个 $0<t\le1$，使每个正整数 $N$ 都满足

$$
\#\{1\le n<N:\tau^+(n)<t\tau(n)\}\le N/2.
$$

因此该阈值的事件不可能有自然密度 1。即使允许先删去一个零密度集合，也无法使剩余整数上的 $\tau^+(n)/\tau(n)$ 趋于 0。证明给出依赖估计常数的阈值，未计算最优阈值。

[论文依赖图](paper/PROOF_GRAPH.md) · [Lean 执行图](PROOF_GRAPH.md) · [任务与声明](case.json) · [独立目标](target-spec.lean) · [证明项](proofs/) · [边界检查](statement-check.lean)

## 核对题面

以 $B(t)$ 表示严格事件，以 $L(a)$ 表示正整数上满足 $\tau^+(n)\le a\tau(n)$ 的事件。前缀比例 $D_N(A)=\#(A\cap[0,N))/N$ 使用实数除法，Lean 中 $D_0(A)=0$。正整数 $n$ 的因子 $d$ 满足

$$
\lfloor\log_2 d\rfloor=k\quad\Longleftrightarrow\quad 2^k\le d<2^{k+1}.
$$

[桶集等式](proofs/bins.json)还证明了 $k\le\lceil\log n/\log 2\rceil$，所以用有限范围内的实数区间逐桶检查，与用 `Nat.log 2` 取像得到完全相同的集合。$0$ 的自然数因子集为空，严格比较 $0<0$ 为假。[前缀等式](proofs/interval.json)把只计正整数的版本和自然数版本逐项对齐。例子 $n=6$ 有四个因子，桶号为 $0,1,1,2$，因此 $6\in L(3/4)$ 且 $6\notin B(3/4)$。

| 验收声明，均在 `Miner448` 下 | 精确内容 |
| --- | --- |
| `erdos_448` | 否定 [Formal Conjectures 主问题](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/448.lean#L85) 的全称断言 |
| `negative_answer` | [SpringSense 正整数和实数区间版](https://github.com/SpringSense-Innovation-Institute/ai-for-math-lean/blob/7222fb34e4763dc4609621f0e0e8c3aa5b51a9b6/erdos-problems/erdos448/Challenge.lean) 的 `NegativeAnswer` |
| `no_zero_density_exception` | [论文第 18 页 C4](https://numdam.org/item/AIF_1981__31_1_17_0.pdf#page=3) 的否定，沿 $\mathrm{atTop}\sqcap\mathcal P(E^c)$ 表示删去 $E$ 后的极限 |
| `fixed_gap` | 对同一个正阈值，所有截点的严格事件比例都不超过 $1/2$ |
| `theorem_one` | [论文第 19 页定理 1](https://numdam.org/item/AIF_1981__31_1_17_0.pdf#page=4) 的非严格事件上密度界，含 $a=0,1$ |
| `hall_tenenbaum` | $t\to0^+$ 时 $\overline d(B(t))=O(t\log(2/t))$ |

## 原文依赖与实现选择

[Erdős 与 Tenenbaum 的原论文](https://numdam.org/articles/10.5802/aif.815/)发表于 1981 年《Annales de l'Institut Fourier》第 31 卷第 1 期，第 17–37 页。[11 节点数学蓝图](paper/case.json)对应[中文分段摘要](paper/source.txt)，记录从第 18 页 C4 到第 32 页定理 1 证明的依赖。[33 节点执行图](case.json)记录实际 Lean 任务。两图体现了在筛选因子和估计均值时的不同选择。

| 原文步骤 | 本次 Lean 实现 |
| --- | --- |
| 第 22–27 页的引理 1、2、4 估计乘性平均，控制异常集，并为正常整数保留足够多的规则因子 | [Means](Miner448/Means.lean) 证明短区间素数和、Mertens 型界、带权计数和素因子个数的指数矩。异常集按尺度选取 |
| 第 28 页命题 1 对筛选后的桶重数用柯西不等式 | 对全部桶重数 $b_k$ 用柯西不等式，得到 $\tau^2\le\tau^+ E$，其中 $E=\sum_k b_k^2$ 数同桶有序因子对。[能量证明](proofs/energy.json) |
| 第 28–29 页命题 2 提取最大公因数，按尺度组织近邻因子对 | 对无平方因子 $n$，约分后的互素对 $(a,b)$ 满足 $ab\mid n$ 和 $1/2<a/b<2$。归一化能量 $E/\tau$ 由 $1/\tau(ab)$ 的和控制。按 $ab$ 的最大素因子分组，单列 $(1,1)$。[约分](proofs/reduction.json) · [分尺度](proofs/scales.json) |
| 第 29–32 页命题 3、4 给出单尺度平均与求和界，再取 $\sigma=\theta=2$ 平衡正常项和异常项 | [Scales](Miner448/Scales.lean) 采用边界 $\exp(2^j)$。小支撑用 $3/4$ 分数权，大支撑用 Rankin 估计。早期尺度用统一均值，晚期把异常集的大小和正常项的衰减分别求和。[加权](proofs/weighted.json) · [均值](proofs/means.json) · [Markov](proofs/markov.json) |

实际采用 [Ali Uyar 的有限计数证明](https://github.com/lefttosolve2/open-math-agents/blob/29d2466aae6d2998cb25b94375dd95807fd39687/proofs/Erdos448.erdos_448.variants.hall_tenenbaum_upper_bound.lean) 得到更强的上界，再推出 1981 年定理 1。原文中带筛选权的四个命题保留在数学蓝图中，没有分别按原公式形式化。完整的对数渐近还需要匹配的下界，分布函数的存在性也未列入本次目标。

## 从有限计数到否定结论

1. 先对[无平方因子整数](proofs/squarefree.json)统计 $B(t)$。把普通正整数写成 $n=dm$，其中 $d$ 的每个素因子指数至少为 2，$m$ 无平方因子且与 $d$ 互素。由 $\tau^+(m)\le\tau^+(dm)$ 和 $\tau(dm)=\tau(d)\tau(m)$，只需计数 $m\in B(t\tau(d))$。若放大后的阈值超过 $1/2$，改用区间长度界。利用 $\sum_{d\le X,\ d\text{ 为强力数}}\tau(d)/d$ 有一致上界，[转移证明](proofs/transfer.json)给出绝对常数 $K>0$，使 $0<t\le1/2$ 时 $\#(B(t)\cap[1,X])\le KXt\log(2/t)$。
2. 在[前缀转换](proofs/prefix.json)中取 $X=N-1$。取上极限得到 [Hall–Tenenbaum 上界](proofs/density.json)。同一前缀估计还给出原文幂次界。对 $0<a\le1/4$，用 $L(a)\subseteq B(2a)$ 和 $\log(1/a)\le a^{-\eta}/\eta$。对 $1/4<a\le1$，用 $1\le4a^{1-\eta}$。$L(0)$ 为空。于是对每个 $\eta>0$ 可取 $C=\max(2K/\eta,4)$，得到所有 $N$ 上的 $D_N(L(a))\le C a^{1-\eta}$。[幂次界和定理 1](proofs/power.json)
3. 取 $\eta=1/2$，令 $t=(2(C+1))^{-2}$。则 $D_N(B(t))\le C\sqrt{t}\le1/2$。若原题断言成立，令 $N\to\infty$ 就会得到 $1\le1/2$。[固定阈值和主问题](proofs/negative.json)
4. 若存在零密度集 $E$ 使其补集上的比值趋零，从某个 $M$ 起每个整数就属于 $E\cup B(t)$。故 $1\le D_N(E)+D_N(B(t))+M/N$ 对所有 $N>0$ 成立。右边首尾两项之和最终小于 $1/2$，与固定阈值界矛盾。[原文 C4](proofs/c4.json)

## 代码来源与复现

- [Basic](Miner448/Basic.lean) 选取 Formal Conjectures 的 [密度定义](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjecturesForMathlib/Data/Set/Density.lean) 与桶计数，并保留 SpringSense 的 Stage4 正整数接口。固定阈值的选取参考 [SpringSense P120FT](https://github.com/SpringSense-Innovation-Institute/ai-for-math-lean/blob/7222fb34e4763dc4609621f0e0e8c3aa5b51a9b6/erdos-problems/erdos448/Erdos448/stage7/tasks/ROOT-13/recovered/P120FT.lean) 的平方根估计。这里只移植了接口，本地证明了桶集、事件和前缀的等式。
- 数论模块与任务中的有限计数证明移植自 [Uyar 的开源证明与说明](https://aliuyar.dev/math/hall-tenenbaum-erdos-448-lean4/)。对应 open-math-agents PR 66392，源文件 Git 对象为 `d9adac9cf3a5865db4209a208cbc0252e9ce868b`。强力数分解、互素因子处理与 Mertens 估计分别沿用 amp2600、marcusbuffett 和 deepqntm 的工作。拆分模块并适配了 Lean 4.30 的因数分解 API 和分类讨论。详见[来源行号](formalization.txt)和[许可证](LICENSE.upstream)。
- `target-spec.lean` 只导入 Mathlib。运行时单独核对冻结声明和最终证明，对六个目标均要求精确类型相等。签名模板 `Challenge.lean` 中的占位符不参与成品证明。成品只导入已检查的复用模块。

从仓库根目录运行，使用新的输出目录。以下命令从 #733 的 Lake 工程复用相同版本的依赖包。若本地尚无 #733 环境，去掉 `--reuse-dependencies` 及其参数，按锁定版本安装依赖。

```sh
python3 -m math_miner plan examples/erdos-448/paper --paper-only
python3 -m math_miner graph examples/erdos-448/paper --paper-only
python3 -m math_miner plan examples/erdos-448
python3 -m math_miner graph examples/erdos-448
python3 -m math_miner prepare examples/erdos-448 .math-miner/erdos-448-replay \
  --reuse-dependencies .math-miner/erdos-733-verified/lean
python3 -m math_miner replay .math-miner/erdos-448-replay examples/erdos-448/proofs
python3 -m math_miner history .math-miner/erdos-448-replay
(cd .math-miner/erdos-448-replay/lean && lake env leanchecker --verbose Miner448 Foundation Reuse TargetSpec Solution)
```

## 本次验收

Lean 4.30.0 与 Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`。45 条声明中，准备阶段检查并直接复用 8 条，其余 37 个证明项分成 17 个任务，含 20 个适配项和 17 个新增项。全部任务一次通过。内核与公理审计、六个精确目标签名、附加检查均通过，`leanchecker` 在现有导入环境中逐一重放了 7 个本地模块。未运行 Comparator。

[最终 Lean 文件](../../verified/erdos-448/Solution.lean) · [验收回执](../../verified/erdos-448/receipt.json) · [公理输出](../../verified/erdos-448/axioms.log) · [模块重放](../../verified/erdos-448/leanchecker-modules.log) · [归档核对](../../verified/erdos-448/consistency.log)

本地验收产物在 Git 忽略的 `.math-miner/erdos-448-verified/` 中。复现所需的 Lean 支持模块、源码许可、任务声明、证明项和独立题面都保存在本案例目录。
