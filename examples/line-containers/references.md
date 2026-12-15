# 来源和参数选择

- [Jiaxi Nie，arXiv:2609.07736v1](https://arxiv.org/pdf/2609.07736v1)给出 Erdős #664 的完整设计反例。这里沿用把每条线上 r 个点组成的集合看作超边的思路，并把容器的单步缩小和迭代计数分开。
- [Campos 与 Samotij，定理 A](https://arxiv.org/pdf/2408.06617v2#page=3)为原超边提供权重很小的覆盖。本例从[项目的定理 A 案例](../hypergraph-containers/README.md)复用权重非负性、单调性和容器族推论。引用和提取后的摘要均列在 [case.json](case.json) 的 verified_modules 中。

本例在一般有限点线系统上推导参数。记 N 为本轮点数，h=N/(8q)，p=r/(hz)。每个大小为 t 的覆盖边，在线上 s 个点的所有 r 元子集中，最多占 (r/s)^t 的比例。对每条线分开使用这一估计，然后利用任意两线至多相交一点，把各条线用到的覆盖权重加起来。显式常数仅用于本项目的后续估计。
