# 2026-12-15 · 43 · 完整设计的任意固定系数反例与定量交数下界

[案例与复现](../examples/erdos-664-block-design/README.md) · [原论文路线](../examples/erdos-664-block-design/paper/PROOF_GRAPH.md) · [执行图](../examples/erdos-664-block-design/PROOF_GRAPH.md) · [独立题面](../examples/erdos-664-block-design/target-spec.lean) · [来源与许可](../examples/erdos-664-block-design/references.md)

## 结论

[第 04 批](2026-12-13-04-erdos-664-logarithmic-bound.md)实现了 Alon 的部分设计反例。本批要求每对不同点恰好共属一个块。对于任给系数 c<1 和自然数 N，存在 N<n≤m<2n 的设计，所有块的大小都超过 c√n。任给击中集，都有一个块与它相交 x 个点，同时满足 x>N 和 ln n<10000x³。由点对唯一性也推出部分设计的全系数反例。原题两个版本分别按 [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7441e68a675cd0ca96ef50b04d55ae163ce8c2bc/FormalConjectures/ErdosProblems/664.lean#L50-L79)核对。

## 证明拆分

- 参考 [Jiaxi Nie 原论文](https://arxiv.org/pdf/2609.07736v1#page=1)，把射影平面上所有线限制到同一个保留点集。按固定提交从 [Mira Leung 的 Lean 证明](https://github.com/miraleung/formal-conjectures-proofs/tree/1c0bc1e398939d7f6bb512efbb0c844a60a33041/erdos-664-block-design)提取几何、加权容器与有限计数引理。上游的最终结论和选择点集的定理未导入。
- 取 k≥2 和素数 q≥2^(4096k³)。在每点使用 2k 个独立标签，至少有一个标签入选就保留该点。每条线遗漏至少 1/k 比例的样本占比至多为 2^(−q−1)。对所有线相加小于一半。
- 若击中集与每条线都至多交 k 个点，则它位于某个小容器内。在该容器内选取交集互不相交的轻线，每个交集至多涉及 24k² 个标签。对容器递归参数同时归纳，证明所有容器的坏样本总比例小于一半。因此存在合格点集。双计数得到足够多的保留点与足够大的块。由 Bertrand 定理选择适当素数，消去参数 q。详见[逐步推导](../examples/erdos-664-block-design/derivation.md)。

## 验证与限制

- 先核对原论文与[上游登记](https://data.palomar-registry.org/entries/PALOMAR-2026-12-09-000060-v1.json)。将固定源码从 Lean 4.35.0-rc2 适配到项目的 4.30.0。分别使用下载的原始文件和空缓存副本中的 `fetch`，得到逐字节相同的模块。版本、取用范围和 SHA-256 保存在[来源锁](../examples/erdos-664-block-design/sources.lock.json)。
- 草稿单独编译后拆成 56 个数学节点、55 条 Lean 声明、29 个任务。Math Miner 整案首轮通过，核对 16 项独立目标与[另 8 个例子](../examples/erdos-664-block-design/statement-check.lean)。[87 条实际依赖](../verified/erdos-664-block-design/dependencies.json)与预检相符，无不可达声明。[公理审计](../verified/erdos-664-block-design/axioms.log)、[5 个项目模块重放](../verified/erdos-664-block-design/leanchecker-modules.log)、运行与归档核对、3 项归档测试通过。未运行 Comparator。
- 本批得到任意大规模的存在性，未要求每个足够大的整数都能作为规模，也没有覆盖 c=1。Nie 定理 1.2 在 c=0.6 时的 log n/(100 log log n) 下界较强。[按原文路线归纳的五项待形式化内容](../examples/erdos-664-block-design/paper/notes.md)与本批已验收结论分开保留。

## 归档核对

下表由日志工具离线核对归档后生成。此步骤不运行 Lean。

| 案例 | 任务数 | 验收目标与回执 | 证明 | 文件清单 |
| --- | ---: | ---: | --- | --- |
| [erdos-664-block-design](../examples/erdos-664-block-design/README.md) | 29 | [16](../verified/erdos-664-block-design/receipt.json) | [Lean](../verified/erdos-664-block-design/Solution.lean) | [已核对](../verified/erdos-664-block-design/manifest.json) |

本表共 1 个案例，16 项验收目标。

<!-- math-miner-snapshot-v1 {"docs":"981285f273ca38c4e6a38449549c2cabb7f0c1283bab0afcc4bcb84e9dcadcd2","examples":"f26a979edeec5edf7c044f6fa3ae6190c49fd8525f23128d5285dde68090043c","indexes":"d686a05ec77b91b8f7400a3443512ca9491006e1d062322fba646852517d72b3","math_miner":"3887b36f0a2d0436f7838e626dbb93f8f9fd467aa0d8f8addf8ece7864a15f90","root":"30d50c69353ab73ac8fdd75c37fd2e39e6f2a1d33944599d79efebf7886eb029","scripts":"e5d061e7df28822490162c238e67a6f3300c9324165a7d05596f74b1cfdf13ce","tests":"7d21a413a05e90a5de1d8e0c0b1fff65f9921bbb1493ed0b4272e33a32c12bb4","updates":"8aeed152650bcc266b7bdc756021b8baaf981c5c77ede3a1405124b4d54e5827","verified":"dd0eb64e71ed189e4caee8a7d305c014b39061d29d0bf15bee1a50d8f75e0308"} -->
