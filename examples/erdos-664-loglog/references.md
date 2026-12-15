# 文献、上游代码和验证边界

## 数学来源

[Jiaxi Nie，Block Designs with Large Transversal–Block Intersections，v1](https://arxiv.org/abs/2609.07736v1)的[定理 1.2](https://arxiv.org/pdf/2609.07736v1#page=1)给出允许任意大规模的完整设计反例，块大小系数 0.6，交数至少为 log n/(100 log log n)。本例用自然对数。[独立题面](target-spec.lean)首先声明这一结论，另列项目加强版及有限估计。这里没有主张任何优先权。

| 原文步骤 | 本例采用的证明 |
| --- | --- |
| 共线点集超图与小容器 | 由 [Campos–Samotij 定理 A](https://arxiv.org/pdf/2408.06617v2#page=3)和[单线覆盖成本](../line-containers/derivation.md)推出减半，不使用 Nie 引用的 Balogh–Samotij 定理 2.1 版本 |
| 大块的保留 | 在每点的 2s 个独立公平位中，至少有一个为真就保留该点。将[已有的遗漏计数](../erdos-664-block-design/derivation.md)用于参数 s |
| 控制相关性 | 用[公平位上的局部击中估计](../cube-hitting/derivation.md)，相关邻居定义可对照 [Yufei Zhao 讲义第 8 章](https://yufeizhao.com/pm/8.pdf#page=1)，没有形式化一般 Janson 不等式 |
| 改用诱导子设计 | 从同一平面抽取一个公共点集，所有直线共同限制到它上面，保持任意不同两点恰有一个公共块 |
| 参数消元 | 用 Bertrand 定理取素数阶，比较 k 与 log n/log log n，得到原文版本及任意固定 c<1 的结论 |

[原文蓝图](../erdos-664-block-design/paper/PROOF_GRAPH.md)保留了按论文拆分的五处缺口。那些节点属于原文路线。本例的可执行图见[本地证明图](PROOF_GRAPH.md)，其中使用了不同的中间引理。早期[部分设计案例](../erdos-664/README.md)的逐线采样一般不能保住每对点的共同块。

## Lean 依赖与许可

[来源锁](sources.lock.json)沿用[先前完整设计案例的来源说明](../erdos-664-block-design/references.md)，在固定提交 1c0bc1e398939d7f6bb512efbb0c844a60a33041 提取 [Mira Leung 的 Proof.lean](https://github.com/miraleung/formal-conjectures-proofs/blob/1c0bc1e398939d7f6bb512efbb0c844a60a33041/erdos-664-block-design/Erdos664/Proof.lean)的部分内容。保留原有版权声明与 [Apache 2.0 许可证](LICENSE.upstream)。适配为 Lean 4.30.0 后的摘要记录在锁中。上游文件不随仓库分发。

以下是 [case.json](case.json) 锁定的本地导入。提取前先检查各来源的归档，连同所需的传递依赖重编译。

- CheckedPG 取自[第一个完整设计案例](../../verified/erdos-664-block-design/Solution.lean)。用到的有几何、第一类坏样本、重编号及密度转换，不取立方根下界或其最终存在性结论。
- CheckedHits 取自[布尔立方](../../verified/cube-hitting/Solution.lean)的 degree_bound。
- CheckedHC 取自[容器定理](../../verified/hypergraph-containers/Solution.lean)。它为 CheckedLines 提供覆盖证书和非负权重估计。
- CheckedLines 取自[点线容器](../../verified/line-containers/Solution.lean)的 cascade。
