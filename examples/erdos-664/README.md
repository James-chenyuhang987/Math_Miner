# Erdős #664 · 部分设计反例与显式对数下界

`Miner664.logarithmic_bound` 形式化 Alon 定理 2.1。对所有充分大的素数幂阶 $q$，取 $n=q^2+q+1$。有 $n$ 个块，每块严格大于 $\frac25\sqrt n$，任意两块至多共享一个点。每个击中全部块的集合 $B$ 都与某块相交至少 $\frac1{10}\log_2 n$ 个点。 [Alon 原稿，第 2–3 页](https://web.math.princeton.edu/~nalon/PDFS/remark191.pdf#page=2)

对任意自然数 $K$，存在定义在 $n$ 个点上的 $n$ 个块 $A_i$，使每个块大小严格超过 $\frac25\sqrt n$，任意两个不同的块至多共享一个点，并且每个击中全部块的集合 $B$ 都满足 $\exists i,\ \lvert B\cap A_i\rvert>K$。`Miner664.exists_counterexample` 给出逐 $K$ 的反例，`Miner664.erdos_664_two_fifths` 将它写成题面的否定命题。`statement-check.lean` 独立写出并核对两个陈述。 [Formal Conjectures · Erdős #664](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/664.lean)

[目标陈述](target-spec.lean)独立保存官方的 `two_fifths` 命题和 Alon 定理 2.1 的显式下界。Math Miner 在准备队列前检查签名，在整库验收时再次核对，并把两项目标的范围写进回执。

## 固定常数反例

这个分支沿用 Alon 定理 2.1 的射影平面随机构造。设 $r=q+1$、$n=q^2+q+1$ 与 $u=K+1$。先固定 $K$，据此选择足够大的素数阶 $q$。 [Alon 原稿，第 2–3 页](https://web.math.princeton.edu/~nalon/PDFS/remark191.pdf#page=2)

| 依赖 | 本案例的数学推导 |
| --- | --- |
| 射影平面与关联正则性 | 直接共享 #732 的平面接口和素数幂存在性。对每点 $p$，过 $p$ 的线去掉 $p$ 后分割其余各点，由此推出点度为 $r$。点对确定唯一线也保证任意两线至多共享一点。 |
| 独立取样与二项下尾界 | 从每条线独立以 $1/2$ 保留各点。对所有线应用块大小阈值 $2r/5$，对所有点应用保留度阈值 $r/4$。两个坏事件的概率分别至多 $n e^{-r/50}$ 与 $n e^{-r/8}$。 |
| Claim 2.2 的固定击中集估计 | 对任何 $\lvert T\rvert\le4ru$，总交数为 $r\lvert T\rvert\le8un$，至少半数线各含 $T$ 的至多 $16u$ 个点。每条这样的线所得的块避开 $T$ 的概率至少为 $2^{-16u}$。由逐线独立性，$T$ 击中全部块的概率至多 $\exp(-2^{-16u}n/2)$。 |
| 并集界与好样本 | 大小至多 $4ru$ 的点集都可扩充到某个长度 $4ru$ 的点序列的像。由此多出一个 $n^{4ru}$ 因子。利用 $n\le r^2\le2n$ 和 $\log r/r\to0$，对固定 $u$ 取充分大的素数阶，使三个坏事件概率之和小于 1。 |
| 平均相交数 | 所有交集至多 $K$ 时，逐块计算交集给出上界 $nK$。逐点计算给出下界 $r\lvert B\rvert/4$，所以 $\lvert B\rvert\le4rK$。好样本排除了这种大小的击中集。 |
| 题面桥接 | 由 $\sqrt n\le r$ 得到严格块大小阈值，用 `Fintype.equivFin` 重编号点并传递有限集合的交集和基数。 |

## 显式对数下界

1. **点度下尾界。** 将每个关联的保留位转为取值 $\pm1$ 的变量。若点度至多 $2r/5$，该和至多 $-r/5$。Hoeffding 界给出逐点坏事件概率至多 $e^{-r/50}$。块大小使用相同阈值，沿用已有行下尾界。
2. **固定候选集。** 对 $\lvert T\rvert\le(3/10)\sqrt n\log_2 n$，用 $r\le(16/15)\sqrt n$ 控制所有原始交集的总数。至少有 $n/5$ 条线至多交 $(2/5)\log_2 n$ 个点。每条这样的线以至少 $n^{-2/5}$ 的概率避开 $T$，所以 $T$ 击中所有块的概率至多 $\exp(-n^{3/5}/5)$。
3. **可变大小的并集界。** 令 $s=\lfloor(3/10)\sqrt n\log_2 n\rfloor$。长度 $s$ 的点序列的像覆盖所有大小至多 $s$ 的候选集，故概率至多 $n^s\exp(-n^{3/5}/5)$。由 $(\ln n)^2=o(n^{1/10})$，它最终小于 $1/3$。与块大小、点度的坏事件合并，总概率仍小于 $1$。
4. **平均相交数。** 好样本中，每个击中集有超过 $(3/10)\sqrt n\log_2 n$ 个点。结合 $r\ge\sqrt n$ 和保留点度下界，双计数给出总交数至少为 $(3/25)n\log_2 n$。重编号后，得到题面所需的 $(1/10)\log_2 n$ 下界。 [Alon 原稿，第 3 页](https://web.math.princeton.edu/~nalon/PDFS/remark191.pdf#page=3)

## Lean 与 Math Miner

[原文定位](source-notes.md)、[依赖蓝图](case.json)和[生成的证明图](PROOF_GRAPH.md)可以交叉核对。蓝图按 Lean Blueprint 的做法记录声明及其依赖。Math Miner 进一步用任务块封装证明项，后续任务只能使用已验收的上游证明。 [Lean Blueprint 文档](https://github.com/PatrickMassot/leanblueprint)

- **几何**通过 `lean.shared_modules` 从 [#732 案例](../erdos-732/README.md) 读取八个 Lean 模块。准备运行时将源码按模块名复制到冻结输入，运行因此可独立重放。
- **概率**在 [Miner664/Probability.lean](Miner664/Probability.lean) 中移植一般有限集上的公平位乘积测度、Hoeffding 下尾界与行击中概率。 [通用概率引理的来源](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos664) · [上游声明与许可证](LICENSE.upstream)
- **证明项**在 [proofs](proofs/) 中按 14 个任务保存。固定常数反例有 8 个任务，显式下界增加 6 个。每个任务由 Lean 编译并审计其传递公理。

这个案例也暴露了任务验证的一处遗漏。重检上游证明时，验证器会一并检查同一任务块中的其他引理。现在它递归加载这些引理所在任务块的前置证明，声明层的依赖关系仍可按实际调用记录。

## 重放

在项目根目录运行。已有同 Lean 版本和同 Mathlib 提交的 #732 缓存时，可使用以下命令。首次运行可省略 `--reuse-dependencies` 参数及其值，由 Lake 取得固定依赖。

```sh
python3 -m math_miner plan examples/erdos-664
python3 -m math_miner graph examples/erdos-664
python3 -m math_miner prepare examples/erdos-664 .math-miner/erdos-664-run \
  --reuse-dependencies .math-miner/erdos-732-two-sided/lean
python3 -m math_miner replay .math-miner/erdos-664-run examples/erdos-664/proofs
```

`replay` 最后构建 `lean/Solution.lean`、校验独立题面文件并写入 `verification-lean-kernel-and-axiom-audit.json`。验收固定 Lean 4.30.0 与 Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`。

已有旧版 #664 验收运行时，可在 `prepare` 与 `replay` 之间执行 `carry NEW_RUN OLD_RUN`。旧证明会在新环境中重新检查，`replay` 再处理剩余任务。
