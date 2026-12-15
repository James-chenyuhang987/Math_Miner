# 来源与复用范围

- [Aldous，1997，Corollary 2](https://doi.org/10.1214/aop/1024404421) 给出临界窗分量向量的分布极限。[可读版本的第 3 页](https://escholarship.org/content/qt5s77j58b/qt5s77j58b_noSplash_2827d3aa70ed7a526db5fb6e9bf213b0.pdf#page=3) 与独立蓝图对应。
- [Erdős #745](https://www.erdosproblems.com/745) 有临界点与临界点外的区别。[Formal Conjectures 的三个题面](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/745.lean) 采用独立边模型。题面定义保留版权和 Apache 2.0 声明，见 LICENSE.formal-conjectures。去掉元数据，将命题改成 Prop 定义，另写五项本地规格。
- [plby/lean-proofs 的 Erdos745 子目录](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos745) 以及同一提交的 [Erdos746](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos746) 提供组合概率引理。上游已经有三个题面的证明。Math Miner 复用了下层证明，重写了概率组合与定量推导。本次没有直接导入原题的终局定理。
- 锁文件逐项记录 48 个模块。Prufer、TreeCounting、MeanBounds、CriticalUpper 含 Lean 4.30 适配，包括图对称性、邻居集合并集与 convert 产生的子目标。keep_lines 指经过字面修改后保留的闭区间。去掉总装模块及会直接给出答案的结论。
- [上游许可说明](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/LICENSE) 只明确提及部分外部文件。没有推定全部支持模块的再分发许可。此目录只提供来源、版本、变换、校验摘要和本地证明。请在运行 Lean 前审阅锁定的代码。
- [SpringSense 的另一题面](https://github.com/SpringSense-Innovation-Institute/ai-for-math-lean/blob/7222fb34e4763dc4609621f0e0e8c3aa5b51a9b6/erdos-problems/erdos745/Challenge.lean) 固定边数。临界点的独立边证明本身不能直接给出指定边数下的结论。
