# 来源与结论范围

- [Erdős 1981 年原文第 12 页公式 (2)](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=12)提出全部确定直线大小列表的计数与极限问题。这里沿用[原案例](../erdos-733/README.md)取点和直线的定义，相关许可见 [LICENSE.upstream](LICENSE.upstream)。本例限定子族的定义、下界推导和比值比较均见[本项目推导](derivation.md)。
- [Erdős 1942 年原文第 437 页公式 (3)](https://www.renyi.hu/~p_erdos/1942-02.pdf#page=1)给出分拆数对数的渐近式。调用[本项目的 Lean 结果](../partition-growth/README.md)，复用的是对数主项。
- [Erdős 和 Richmond](https://doi.org/10.1007/BF01202789)研究可实现为图度数列的分拆。[Melczer、Michelen 和 Mukherjee](https://arxiv.org/abs/2003.12872)研究图形分拆概率和分拆之间的可比性。两份分拆的逐层比较受到这一问题启发。证明没有依赖随机分拆的分布定理、图形分拆的概率估计或未经验证的渐近假设。
- 几何部分使用[共享交点构造](../erdos-733-crossings/README.md)。[共点计数](../erdos-733-pencil/README.md)给出比较常数，原问题的聚点结构和上界见[点对恢复与抽样](../erdos-733-profile/README.md)。
- 下界 $2\pi/\sqrt 3$ 适用于全部列表。与之相等的上界只对上述受限列表证明。没有把这一推导或精确常数归给原论文，也没有断言优先权。
