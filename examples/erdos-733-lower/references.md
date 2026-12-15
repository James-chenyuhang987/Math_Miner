# 来源与范围

- [Erdős 原文第 12 页公式 (2)](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=12) 由点集内的每一对点作直线，统计全部不同直线上的点数。原文指出下界易得，接着询问归一化对数的极限是否存在及其值。
- [Szemerédi–Trotter 1983，定理 4](https://trotter.math.gatech.edu/papers/38.pdf#page=10) 证明可选直线版本的上界。这里复用[原案例](../erdos-733/README.md)及其[验收归档](../../verified/erdos-733/receipt.json)，由包含关系转到全直线版本。
- [Formal Conjectures #733](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/733.lean) 同时列出两个版本，标明极限问题。独立题面以实平面、有限点集、有限直线集和排序列表重新表述目标。基础定义及原案例模块来源见[许可证](LICENSE.upstream)和[原案例的来源说明](../erdos-733/README.md)。
- [本案例的推导](derivation.md)给出具体构造、互补多重集计数和显式误差。原文没有写出该推导，也未给出这里选择的下界常数。本例未使用整数分拆数的渐近公式，不对最优性或首创性作判断。
