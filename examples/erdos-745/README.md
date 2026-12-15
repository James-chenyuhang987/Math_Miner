# Erdős #745 · 随机图的第二大连通分量

[论文依赖图](paper/PROOF_GRAPH.md) · [Lean 依赖图](PROOF_GRAPH.md) · [逐步推导](derivation.md) · [来源与改动](references.md) · [独立题面](target-spec.lean) · [验收快照](../../verified/erdos-745/receipt.json)

在 $G(n,p)$ 中，每条边独立出现。记 $L_2$ 为第二大分量的顶点数，大小相同的分量各占一位，缺项补零。

## 核心结果

取 $s=n^{2/3}$。在 $p=1/n$ 时，对每个 $\varepsilon>0$ 都有 $0<c<C$，充分大的 $n$ 满足

$$\Pr(c s \le L_2 \le C s)\ge 1-\varepsilon.$$

常数可以依赖误差。Lean 还验证了更具体的选择。令 $g=e^{-19}/(4\sqrt 2)$、$K=\max(1,4/g)$、$D=4e^2+1$，取

$$c=\min(1,\varepsilon/(3K)),\qquad C=\max(2,3D/\varepsilon).$$

只要 $n\ge64$ 且 $s\ge6K/\varepsilon$，**开区间**也有同一下界。这里的数值很保守。证明来自两个有限估计

$$\Pr(L_2\le x)\le K(x+2)/s\quad(x\ge0),\qquad
\Pr(L_2\ge Cs)\le D/C\quad(C\ge1).$$

固定 $\lambda>0$、$\lambda\ne1$ 时，边概率改为 $\lambda/n$，只在小下标处截断到 $[0,1]$。记 $a=(\lambda-1-\log\lambda)^{-1}$。

| 验收声明 | 验证的命题 |
| --- | --- |
| `erdos_745` | 临界点的 $\Theta_{\mathbb P}(n^{2/3})$，含自然数起点 |
| `supercritical` | $\lambda>1$ 且 $A>a$ 时 $\Pr(L_2\le A\log n)\to1$ |
| `noncritical` | $L_2/\log n$ 依概率收敛至 $a$ |
| `effective_interval` | 上述显式开区间与有限阈值 |
| `small_threshold` | 最终非负的 $b=o(s)$ 满足 $\Pr(L_2\le b)\to0$ |
| `no_log_bound` | 临界点任意固定实数 $A$ 都有 $\Pr(L_2\le A\log n)\to0$ |
| `large_threshold` | 若 $b/s\to+\infty$，则 $\Pr(b\le L_2)\to0$ |
| `below_constant` | 固定非临界参数下 $A<a$ 时 $\Pr(L_2\le A\log n)\to0$ |

前三个与 [Formal Conjectures #745](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/745.lean) 对应，其余五项是本案例增加的题面。没有声称 $A=a$ 时的极限，或所有 $n$ 共享一个样本空间时的几乎处处结论。

## 数学路线与复用

[Aldous 的推论 2](https://doi.org/10.1214/aop/1024404421) 通过临界窗的分布极限给出数学解释。执行图走有限组合路线，复用 [plby 的 Lean 分解](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos745)。下尾数窗口里的树分量，上尾数大分量中的顶点。非临界证明按次临界路径期望、超临界独立补边分别处理宏观唯一性。未形式化布朗运动极限定理。

执行图包含 25 个数学节点、26 条 Lean 声明和 15 个任务块。9 项绑定已有引理，6 项适配或连接既有结果，11 项为本案例新写的证明。覆盖模式描述工程来源，不推断数学首创。上游提交、保留范围与移植操作见 [sources.lock.json](sources.lock.json)。

## 从干净目录重建

从项目根目录执行。所有外部 Lean 文件都需在编译前审阅，摘要只保证字节与锁文件一致。

```sh
python3 -m math_miner plan examples/erdos-745
python3 -m math_miner fetch examples/erdos-745
python3 -m math_miner prepare examples/erdos-745 .math-miner/745-run
python3 -m math_miner replay .math-miner/745-run examples/erdos-745/proofs --keep-going
python3 -m math_miner check-archive examples/erdos-745 verified/erdos-745 --run .math-miner/745-run
```

若已检出锁定提交，可给 `fetch` 传入 `--from-dir /path/to/lean-proofs/src/latest`。本次复用 #448 的同版本 Mathlib 依赖，在 `prepare` 后加 `--reuse-dependencies .math-miner/erdos-448-verified/lean`。通过 `leanchecker` 重放 52 个模块。Lean 4.30.0 下未运行 Lake Comparator。单独运行 `check-archive` 只对比归档，不编译 Lean。
