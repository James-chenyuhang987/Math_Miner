# 来源与结论范围

- [Erdős 1981 年原文第 12 页公式 (2)](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=12) 提出全部确定直线上的点数列表计数问题。关于可选线和全直线的定义差异，参见 [Formal Conjectures #733](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/733.lean)。本例沿用[原案例](../erdos-733/README.md)的点、直线和计数定义，相关许可见 [LICENSE.upstream](LICENSE.upstream)。
- 几何部分复用 [#733 下界](../erdos-733-lower/README.md)的选点与避让引理和[列表扩张](../erdos-733-profile/README.md)的无损压缩与子列极限判据。这里增加中心点，精确计算所有至少有一个共点见证的列表数量。
- 解析部分复用 [Erdős 1942 年第 437 页公式 (3)](https://www.renyi.hu/~p_erdos/1942-02.pdf#page=1)的[已验收对数渐近](../partition-growth/README.md)。
- 连接这两个问题的[几何构造与反向计数](derivation.md)在本案例给出。没有将这些推论归给上述论文，也没有声称下界最优或已证明所有列表的增长常数。
