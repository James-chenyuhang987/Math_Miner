# 原文与形式化取舍

- P. Erdős，[On an elementary proof of some asymptotic formulas in the theory of partitions](https://www.renyi.hu/~p_erdos/1942-02.pdf#page=1)，*Annals of Mathematics*，43 (1942)，第 437–438 页，公式 (2)–(5)。校对了[同一扫描的另一份镜像](https://combinatorica.hu/~p_erdos/1942-02.pdf#page=1)，镜像 PDF 的 SHA-256 为 `77dd04eaf3e288d9c010d5f8d5091708f5700206713675b585a462eaf6355dcd`。仓库保留中文推导和页码。
- 第 437 页公式 (2) 旁的印刷初值将零和负指标都记为 0。按此写法代入 n=1 得 p(1)=0，和单部件分拆矛盾。这里采用正整数多重集的定义，零有一个空分拆。直接证明 p(0)=1、p(1)=1、p(2)=2。求和在 kj≤n 时才计入，避免自然数截断减法把负下标误读为零。
- 第 438 页说明下界 (5) 可由更长的计算得到。本例选用有限部分和加指数尾估计把这部分写全，具体参数见[数学推导](derivation.md)。对数主项使用 Mathlib 的 [Basel 求和](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/NumberTheory/ZetaValues.lean#L452) `hasSum_zeta_two`，以及 `hasSum_coe_mul_geometric_of_norm_lt_one`。几何级数估计仅在 x>0 使用。
- 本例只涉及公式 (2)–(5)。没有得到该文公式 (1) 的相对误差渐近，也没有给出 [Hardy–Ramanujan 原文](https://ncatlab.org/nlab/files/HardyRamanujanAsymptoticFormulae.pdf)中分拆数首项的乘法常数。
