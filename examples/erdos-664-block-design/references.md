# Erdős #664 · 来源、许可和结论范围

## 数学来源

- [Erdős 1981](https://www.renyi.hu/~p_erdos/1981-16.pdf) 提出每对不同点恰好被一个块覆盖的设计问题。本文中击中集与每个块都至少有一个公共点。
- [Alon 定理 2.1](https://web.math.princeton.edu/~nalon/PDFS/remark191.pdf#page=2) 研究部分设计。[本项目先前的案例](../erdos-664/README.md)已用逐线独立删点实现块大小系数 2/5 及 0.1 倍以 2 为底的对数下界。逐线删点可能留下未覆盖的点对。
- [Jiaxi Nie 的论文 v1](https://arxiv.org/abs/2609.07736v1) 在[定理 1.2](https://arxiv.org/pdf/2609.07736v1#page=1)给出完整设计，块大小超过 0.6√n，每个击中集与某块的交数至少为 log n/(100 log log n)。见[论文路线](paper/notes.md)与[论文图](paper/PROOF_GRAPH.md)。这里仅陈述数学内容和来源，不分发论文。
- 本项目沿用先选取公共点集、再把每条线限制到该点集的思路。用 2K 轮抽样、对递归参数的统一估计和 Bertrand 定理得到系数任意小于 1 的版本。交数下界为 (ln n/10000) 的立方根。它随 n 增长的速度较低，不能据此声称已经形式化了 Nie 定理 1.2 中的增长率。这里不主张优先权。

## Lean 来源

- [Formal Conjectures 固定版本](https://github.com/google-deepmind/formal-conjectures/blob/7441e68a675cd0ca96ef50b04d55ae163ce8c2bc/FormalConjectures/ErdosProblems/664.lean#L50-L79)中的主问题与完整设计变体，在[独立题面](target-spec.lean)中分别写作 `original` 和 `block`。采用 Apache 2.0 许可。
- Mira Leung 的 [Palomar 登记 v1](https://data.palomar-registry.org/entries/PALOMAR-2026-12-09-000060-v1.json)及[上游说明](https://github.com/miraleung/formal-conjectures-proofs/blob/1c0bc1e398939d7f6bb512efbb0c844a60a33041/erdos-664-block-design/README.md)给出固定系数 1/4、任意固定 K 的反例。上游环境为 Lean 4.35.0-rc2。本项目使用 Lean 4.30.0，重新编译所需引理，上游回执不充当本地验收。
- [上游 Proof.lean](https://github.com/miraleung/formal-conjectures-proofs/blob/1c0bc1e398939d7f6bb512efbb0c844a60a33041/erdos-664-block-design/Erdos664/Proof.lean)由 [Apache 2.0 许可](LICENSE.upstream)覆盖，保留原文件版权声明。取用显式素数阶射影平面、加权容器引理、共线超图、有限幂集计数和不相交轻线的证明。点的坐标类型为 PG q，未与 #732 的抽象接口混用。
- [来源锁](sources.lock.json)记录上游提交、原文和转换后 SHA-256。原文第 1–18、41–2578、2669–2701、2716–2924、3404、3497 行参与保留。转换为普通模块，公开需要的定义和引理，为 4.30.0 中的条件表达式引理增加局部别名。锁内行号采用字面替换后的编号。未导入上游最终的好子集存在性定理或否定结论。[本地证明项](proofs/)独立完成抽样估计、参数选择、重编号与题面对齐。
