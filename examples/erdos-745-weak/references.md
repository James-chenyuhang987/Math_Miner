# 参考与证明边界

[Aldous 1997，Corollary 2](https://doi.org/10.1214/aop/1024404421) 描述临界独立边随机图排名序列的极限。[Addario-Berry、Broutin 与 Goldschmidt，Theorem 1](https://www.stats.ox.ac.uk/~goldschm/clcrg.pdf#page=2) 中也可查看该极限的表述。[Janson 与 Spencer](https://arxiv.org/abs/math/0505529)研究临界窗对应的极限点过程。上述结果用于确定研究对象与分解方式，均未以公理或现成的收敛结论导入。

本案例从[本地紧性与临界指数](../erdos-745-tightness/README.md)继续推导。前置模块按旧成品提取。图样本和排名的外部定义来自[同一来源锁](sources.lock.json)，详情见[许可与复用说明](../erdos-745-window/references.md)。此次只需新增有限投影、弱极限判据和指数间的传递。

关键 Lean 接口来自锁定的 Mathlib 版本。

- [投影极限的唯一性](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/MeasureTheory/Constructions/Projective.lean#L149-L160)用于证明所有有限维分布决定乘积空间中的测度。
- [Polish 空间中的可测嵌入](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean)使坐标像测度相等可以拉回到同一个有限指数的序列空间。
- [概率测度的弱拓扑](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/MeasureTheory/Measure/ProbabilityMeasure.lean)提供连续映射和有界连续测试函数。特别地，幂和收敛结论对有界连续函数成立，没有证明无界矩的收敛。
- [子列判据](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Order/Filter/AtTopBot/CountablyGenerated.lean#L137-L150)将任意子列中的进一步收敛子列与原序列收敛联系起来。

本例给出严格的充分必要条件和同一子列上的传递。每段有限排名联合分布的实际全序列收敛仍是待证输入。并未识别布朗游程或宣称数学首创。
