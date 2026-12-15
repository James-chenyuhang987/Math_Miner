# 研究对象与依据

[Aldous 1997](https://doi.org/10.1214/aop/1024404421) 的 Corollary 2 用布朗游程给出临界独立边图的分量大小极限。论文还研究了乘法合并过程的 Feller 性质。[Janson 和 Spencer 的 Remark 1.5](https://cs.nyu.edu/~spencer/papers/pointprocess.pdf#page=3)说明参数随图阶变化和固定边数的相应设定。本例关心每个参数下序列的**边际概率分布**对实参数的依赖。给出的紧性、等度连续性和判据都从项目已验收的有限估计出发。两篇论文的随机过程结论均未用作假设。

## 与上一批的区别

[两种图模型的比较](../erdos-745-transfer/README.md)先给定一个实参数再抽取子列。本批在所有有理参数上同时抽取，再利用任意两个参数间的测试期望差来识别每一个实参数的极限。给出一条公共子列、一族相容的极限分布和全序列判据。表述中的紧集均为实数参数的紧集。没有断言随机图在不同参数之间的耦合、有限时刻联合分布或路径空间中的收敛。

[临界窗](../erdos-745-window/README.md)、[排名](../erdos-745-ranks/README.md)、[紧性](../erdos-745-tightness/README.md)、[弱收敛判据](../erdos-745-weak/README.md)、[两模型比较](../erdos-745-transfer/README.md)五个旧案例以固定摘要的声明闭包接入。图样本及边坐标等外部模块沿用[版本锁](sources.lock.json)与[来源说明](../erdos-745-window/references.md)。

## Mathlib 中的证明接口

- 用可数乘积空间的紧性与第一可数性选出有理参数上的公共子列。参见 [Mathlib 的紧性定理](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Topology/Compactness/Compact.lean)和[序列紧性](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Topology/Sequences.lean)。
- [局部一致收敛](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Topology/UniformSpace/LocallyUniformConvergence.lean)将移动参数与紧集上的一致收敛联系起来。[Lévy–Prokhorov 距离](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/MeasureTheory/Measure/LevyProkhorovMetric.lean)用于量化分布的弱收敛。
- 具体推导见[数学笔记](derivation.md)。本例没有主张新的数学优先权。全序列判据右边的实际前缀收敛仍须证明。
