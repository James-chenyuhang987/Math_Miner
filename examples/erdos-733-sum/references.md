# 参考与适用范围

- [Erdős 1981 年第 12 页公式 (2)](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=12)中的列表含全部确定直线的大小，重复出现的长度都计入。平面与大小列表的独立定义沿用 [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/e5c3d815c566211ed6790b47b921ca8b11902c9b/FormalConjectures/ErdosProblems/733.lean)，许可见 [LICENSE.upstream](LICENSE.upstream)。
- 几何部分使用 [#733 交点构造](../erdos-733-crossings/README.md)中已验收的分离斜率与仿射直线事实，以及[全直线下界](../erdos-733-lower/README.md)的有限交点引理。恢复列表调用[点对恒等式](../erdos-733-profile/README.md)。[四方向网格](../erdos-733-grid/README.md)提供截断和对所有实现的限制和网格中的反例。
- 本例证明点集的平移拼接、网格注入及遗漏列表的数量下界。末步采用[受限子族的增长常数](../erdos-733-degree-two/README.md)。上述推论均为项目内推导，未归于原文，也未核定优先权。对全部列表的精确常数没有增加预设。
