# 2026-12-13 · 05 · Erdős #733 线相容序列上界

## 结果

完成 [Szemerédi–Trotter 定理 4](https://trotter.math.gatech.edu/papers/38.pdf#page=10) 的上界。对每个 $n\ge1$，由平面上 $n$ 个点和任选的一组不同直线产生的非降点数列表共有 $d(n)<2^{C\sqrt n}$ 种。对所有自然数还证明了集合有限且 $d(n)\le\exp(D\sqrt n)$。每条选线至少经过其中两个点，各线点数的重数保留。归一化极限未纳入此次证明。[案例与复现命令](../examples/erdos-733/README.md) · [目标定义](../examples/erdos-733/target-spec.lean)

## 从草稿到证明

[最初的 5 节点蓝图](../examples/erdos-733/draft/PROOF_GRAPH.md) 留下 3 个待补节点。[当前蓝图](../examples/erdos-733/PROOF_GRAPH.md) 有 17 个节点，全部缺口已经关闭。

- **富点直线。** 对 $k\ge2$，先证所有富点直线组成有限集。对任意 $t$ 条这样的线，$k^2\le n$ 时得到 $k^3t\le2304n^2$，$n\le k^2$ 时得到 $kt\le2304n$。高段原拟只计点对，这在分界附近过松。改用 [open-math-agents 的交叉数证明](https://github.com/lefttosolve2/open-math-agents/blob/e7541890d7c761fb113ac998c06a319bbdd1c19a/proofs/mo-297505.lean#L1644)，用相邻点连线构图，分别处理稠密与稀疏情形。原论文从关联数界推导定理 2，本次没有重建定理 1 的覆盖引理证明。
- **分桶与取整。** 参考 [plby 的 Lean 分解](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos733)，使用 $\lfloor\log_2 n\rfloor$ 个桶。每桶用额外标签补足整数容量，标签的重数确定实际长度。证明编码单射、各桶组合数上界及两段几何和估计，显式常数写入 [Estimates.lean](../examples/erdos-733/Miner733/Estimates.lean)。
- **合成与边界。** 以 $A=2304$ 代入乘积界，指数系数加一后换底得到严格不等式。[附加检查](../examples/erdos-733/statement-check.lean) 证明 $n=0,1$ 时可行集合恰好为单元素集 $\{[]\}$，并检查原文定理 2 的严格界可取 $c_2=2305$。

## 验收记录

- Math Miner 使用 Lean 4.30.0 与锁定的 Mathlib，准备阶段直接复用 1 条声明。新运行的 10 个任务共提交 22 个证明项，均一次通过。三项目标为 `Miner733.all_rich_lines`、`Miner733.erdos_733`、`Miner733.line_profile_upper`。
- 目标签名与成品分别核对独立定义。内核、传递公理审计和附加检查通过。三项目标只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。另以 `leanchecker` 对 7 个本地模块逐模块重放，未运行 Comparator。
- 归档证明项与 SQLite 记录一致。检查了冻结输入、依赖图、最终 Lean 文件与回执摘要。8 项框架回归测试全部通过。
- [最终 Lean 文件](../verified/erdos-733/Solution.lean) · [验收回执](../verified/erdos-733/receipt.json) · [公理输出](../verified/erdos-733/axioms.log) · [模块重放记录](../verified/erdos-733/leanchecker-modules.log) · [来源和许可](../examples/erdos-733/LICENSE.upstream)
