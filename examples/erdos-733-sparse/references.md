# 来源、复用与证明范围

- [Erdős 1981 年原文第 12 页公式 (2)](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=12)提出由点集确定的直线大小列表有多少种，以及归一化对数的极限问题。这里保留所有确定直线，按大小排序并保留重数。[问题索引](https://www.erdosproblems.com/733)记录了主问题的数量级。独立题面沿用 [Formal Conjectures 的平面定义](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/733.lean)，见 [Apache 2.0 许可](LICENSE.upstream)。
- [Szemerédi 与 Trotter 的关联界](https://doi.org/10.1007/BF02579194)提供几何估计。此处直接调用[第一个 #733 案例](../erdos-733/README.md)已验收的富点直线界、二进分桶编码和乘积估计，常数 2304 取自该实现。这里把估计用在例外点集上，然后对原始线长计数。
- [Erdős 1942 年原文第 437 页公式 (3)](https://www.renyi.hu/~p_erdos/1942-02.pdf#page=1)的分拆数对数渐近式见[项目证明](../partition-growth/README.md)。[点对还原](../erdos-733-profile/README.md)负责恢复含 2 的完整列表。[交点计数](../erdos-733-crossings/README.md)与[每点至多属于两条大直线时的精确渐近](../erdos-733-degree-two/README.md)提供基准子族和下界。
- 允许例外点、将线长减一后按非例外点数分组，以及最后的比例判据都是本项目的[推导](derivation.md)。没有把这些扩展归于上述论文，也没有作优先权判断。全体列表的归一化对数是否收敛、若收敛是否可能有更大的常数，仍待证明。
