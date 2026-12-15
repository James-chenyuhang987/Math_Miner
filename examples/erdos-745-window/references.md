# 参考依据

- [Aldous，1997，Corollary 2](https://doi.org/10.1214/aop/1024404421) 给出独立边临界窗下的极限分布。本案例的目标是统一的双边概率阶。
- [Formal Conjectures 的 #745](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/745.lean) 与 [上一案例](../erdos-745/README.md) 提供临界点主目标和分量排名约定。
- [SpringSense 的 Challenge](https://github.com/SpringSense-Innovation-Institute/ai-for-math-lean/blob/7222fb34e4763dc4609621f0e0e8c3aa5b51a9b6/erdos-problems/erdos745/Challenge.lean) 中的 Graph、rankSize、probM、criticalWindow 给出有序端点和临界序列约定。本地写出对应定义并证明与简单图模型的第二名同分布。不导入其 AtlasStatement 证明。
- [plby 的 #745](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos745) 提供树分量的联合计数、临界均值和路径递推等基础。参考其临界分支、计数和阶乘矩的分解，增加偏移参数比较、体积论证与固定窗组装。
- [plby 的 #746](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos746) 的 LocalLYM 与 Monotonicity 用于比较递增事件，后者只保留局部双计数与一般图性质部分。另复用 Model、BernoulliFinset 等支撑模块。两组来源同一提交，各文件校验值和 Lean 4.30 适配见 sources.lock.json。上游 [LICENSE](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/LICENSE) 只描述部分外部文件，未将其推定为对全部模块的再分发授权。
