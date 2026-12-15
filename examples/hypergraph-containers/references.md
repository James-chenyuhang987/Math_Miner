# 论文与 Lean 声明对照

Marcelo Campos 与 Wojciech Samotij，[Towards an optimal hypergraph container lemma，arXiv:2408.06617v2](https://arxiv.org/abs/2408.06617v2)，2024 年 9 月 19 日。使用[定理 A](https://arxiv.org/pdf/2408.06617v2#page=3)和[第 3 节](https://arxiv.org/pdf/2408.06617v2#page=8)的算法与证明。项目自行编写 Lean 证明，依赖 Mathlib。

| 位置 | 本例中对应的声明 | 处理方式 |
| --- | --- | --- |
| §3.1 | [基础定义](foundation.lean)中的 move、tailSet、out | 用有限集表示简单超图，选择按层数最小再按基数最大 |
| 引理 3.1 | blocked_mass、choose_query | 直接证明没有查询时已满足停机条件，只用到文中较弱的查询阈值 |
| 引理 3.2、3.3 | clean_next、fewer | 每条新边之前都是独立集，可行独立集数目严格变小 |
| 引理 3.4、3.5 | out_cert、cert_before、yes_free、no_free | 将终态的覆盖证书沿递归传回初始图 |
| 引理 3.6、3.7 | yes_fresh、no_fresh、tail_layer、yes_light、no_light | 对原边求和，两边乘上查询集的权重，避免除法 |
| 推论 3.8、引理 3.9 | upper_mass、lost、gain | 低层旧边的损失至多为新边权重的二分之一 |
| §3.3 的指纹与重建 | pay、decode_step、descend、stable | 对独立集个数强归纳，给出从指纹到完整输入之间均成立的解码性质 |
| 定理 A | theorem_A | 取实际指纹像集，编码与解码函数在无关输入上允许任意值 |
| 用于后续案例的推论 | small_count、containers | 以小子集数量控制容器个数，便于迭代 |

本例参数含 r=1。统一用普通全函数和定义域条件，论文中的两个函数可以由相应限制取得。覆盖超图的边至多 r 个点，这一条也在独立题面中检查。文中的其他容器定理和概率型推论不在本例范围内。
