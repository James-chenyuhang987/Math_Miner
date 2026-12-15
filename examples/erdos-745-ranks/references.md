# 排名界的出处与范围

1. [Janson 与 Spencer 的论文，定理 4.1 与第 7 节](https://arxiv.org/pdf/math/0505529#page=10)。临界窗极限点过程在原点附近的强度正比于 $x^{-5/2}$。从阈值向上积分给出 $x^{-3/2}$ 的计数尺度，反解排名提示 $r^{-2/3}$。极限中固定阈值的渐近本身无法保证有限图中所有可变排名的联合控制。本例用有限计数、二阶矩与几何分档另行证明。
2. [Aldous，1997，推论 2](https://doi.org/10.1214/aop/1024404421) 描述独立边模型的临界序列。这里处理有限图概率阶和统一性。没有以公理形式引入布朗运动、极限点过程或分布收敛。
3. [上一案例](../erdos-745-window/README.md)和[其成品](../../verified/erdos-745-window/Solution.lean)提供单调事件的边数夹逼、路径树高度估计、树分量计数与均值下界、条件化和端点对解码。按声明提取计划依赖闭包，再编译成 PriorWindow 模块。本文档的“复用”均指经核对的引理接口。
4. [plby/lean-proofs 的固定提交](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems) 提供图分量的多重集排序、独立边乘积、有限期望、互不相交坐标的独立性等底层材料。[来源锁](sources.lock.json)固定原件、裁剪移植步骤与生成摘要。沿用[上一案例的许可说明](../erdos-745-window/references.md)，外部模块仅由用户在本地构建，使用或再发布原件时应分别核对原作者授权。
5. [SpringSense #745](https://github.com/SpringSense-Innovation-Institute/ai-for-math-lean/blob/7222fb34e4763dc4609621f0e0e8c3aa5b51a9b6/erdos-problems/erdos745/Challenge.lean)提供端点对、阈值排名和临界序列的约定。[Formal Conjectures #745](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/745.lean)提供第二大分量的题面。本案例是其研究扩展。未假设原仓库直接证明了这里的全排名估计。

根分量的局部性、截断体积的偏差估计和按 $8^i$ 分档的传递在本例任务中展开。声明来源的分类描述工程复用，不评价数学优先权。
