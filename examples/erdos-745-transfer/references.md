# 临界模型转换的依据

[Janson 与 Spencer，Proposition 1.4 及 Remark 1.5](https://cs.nyu.edu/~spencer/papers/pointprocess.pdf#page=3)讨论大分量的截断总质量与数量，指出参数趋于同一极限时可以转到固定边数模型。文中把临界边概率写为 $1/n+t n^{-4/3}$，相应边数为 $n/2+(t+o(1))n^{2/3}/2$。本例中概率写成 $l_n/n$，所以要匹配的是 $(l_n-1)n^{1/3}$ 与 $(2m_n-n)n^{-2/3}$。本文继承这组参数约定。分量排名在加边时可升可降，需要另作估计。

[Aldous，1997 年论文的 Corollary 2](https://doi.org/10.1214/aop/1024404421)给出独立边模型在临界窗的游程极限。[Addario-Berry、Broutin 与 Goldschmidt 的 Theorem 1](https://www.stats.ox.ac.uk/~goldschm/clcrg.pdf#page=2)也给出了整列的表述。本例证明两模型的比较、公共子列与收敛等价，不要求输入上述极限定理。没有把游程分布、全序列收敛或无界矩收敛当作已经形式化的结论。

## 复用边界

- [临界窗](../erdos-745-window/README.md)给出图与无序边集合的对应、单图权重、二项边数矩及尺度恒等式。[排名](../erdos-745-ranks/README.md)给出排名和阈值计数的等价关系。
- [紧性](../erdos-745-tightness/README.md)给出两类概率测度、可分性和收敛子列。[弱收敛判据](../erdos-745-weak/README.md)给出跨指数的传递和不依赖于指数的共同子列。四个本地支持模块从原归档按声明闭包构建。外部图模型使用同一组[版本和摘要](sources.lock.json)，[上游资料与使用范围](../erdos-745-window/references.md)沿用前例。
- 加边后排名平方的双边界、把每个排名与总平方和合并的有界观测量、相邻层均值差及整列比较见[本例推导](derivation.md)。这是本项目采用的推导路线，不主张这些估计为数学首创。
- 锁定的 Mathlib 提供[投影极限唯一性](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/MeasureTheory/Constructions/Projective.lean)、[可测嵌入](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean)、[弱收敛的测试函数刻画](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/MeasureTheory/Measure/ProbabilityMeasure.lean)与 [Lévy–Prokhorov 距离诱导弱拓扑的定理](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/MeasureTheory/Measure/LevyProkhorovMetric.lean)。
