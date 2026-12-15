# 参考资料和结论范围

- [Erdős 原文第 12 页公式 (2) 及其后的问题](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=12)讨论平面点集确定的全部直线的大小列表和相应的归一化对数。本文始终固定这一版本。
- [Alon 论文的讨论](https://web.math.princeton.edu/~nalon/PDFS/sum280.pdf#page=14)也按全部确定直线叙述。可选直线版本的[原上界案例](../erdos-733/README.md)给出所需的全局增长上界。
- [Formal Conjectures #733](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/733.lean)区分两种版本，并给出极限问题的 Lean 题面。独立规格沿用这一题面的点、直线和列表定义。相关许可见 [LICENSE.upstream](LICENSE.upstream)。
- [全直线构造下界](../erdos-733-lower/README.md)提供在任意点集上添加不产生新三点共线的点、恢复多重集和上下限估计。这里的[后续推导](derivation.md)从点对恒等式推出精确扩张公式与严格单调性，进一步得到抽样判据和全部子列极限。未证明上下极限相等，也没有为原论文归入这些附加推论。
