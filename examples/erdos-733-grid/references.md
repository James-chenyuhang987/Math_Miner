# 参考资料和边界

- [Erdős 1981 年原文，第 12 页公式 (2)](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=12)询问平面上全部确定直线的大小列表计数和渐近常数。独立题面的平面、仿射直线及完整列表沿用 [Formal Conjectures 的定义](https://github.com/google-deepmind/formal-conjectures/blob/e5c3d815c566211ed6790b47b921ca8b11902c9b/FormalConjectures/ErdosProblems/733.lean)。许可见 [LICENSE.upstream](LICENSE.upstream)。
- [Szemerédi 与 Trotter 1983 年论文](https://trotter.math.gatech.edu/papers/38.pdf#page=10)研究整套列表的上界。本例调用[第一个 #733 案例](../erdos-733/README.md)的富点直线有限性、[交点构造](../erdos-733-crossings/README.md)的斜率直线及[例外点案例](../erdos-733-sparse/README.md)的列表定义与增长常数。构造所需的二次矩界只用两条不同直线至多共享一个点。
- [上一批](../erdos-733-sparse/README.md)提出的充分条件是每个列表都能选到例外点数为次线性的实现。本例给出该条件的反例，并保留上一批已证的条件命题。下文的四方向构造、阈值及剩余列表比较见[项目推导](derivation.md)。没有把这些扩展归于原作者，也没有主张优先权。
