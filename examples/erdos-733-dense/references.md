# 来源与适用范围

- [Erdős 1981 年公式 (2)](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=12)提问平面配置的全部确定线大小列表的计数及渐近常数。平面与列表独立定义来自 [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/e5c3d815c566211ed6790b47b921ca8b11902c9b/FormalConjectures/ErdosProblems/733.lean)，见 [Apache 2.0 许可](LICENSE.upstream)。
- [Erdős 1942 年分拆渐近式](https://www.renyi.hu/~p_erdos/1942-02.pdf#page=1)调用[本项目的 Lean 证明](../partition-growth/README.md)。零例外点子族的精确渐近式来自[正方形分解与配对编码](../erdos-733-degree-two/README.md)，核心的恢复来自[点对公式](../erdos-733-profile/README.md)。
- [例外点案例](../erdos-733-sparse/README.md)定义受限族。[四方向网格](../erdos-733-grid/README.md)说明为什么有些列表的任意实现都需要大量例外点。[平移拼接](../erdos-733-sum/README.md)提供从高截断和的无例外输入到遗漏列表的单射。
- 本项目的短线重数编码、两类计数比较和取极限推导见[本批推导](derivation.md)。没有把这些结论归于文献作者，也没有主张优先权。结论涉及归一化对数的差，不蕴含普通比例极限。
