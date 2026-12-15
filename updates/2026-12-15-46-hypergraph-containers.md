# 2026-12-15 · 46 · 形式化 Campos–Samotij 定理 A

[第 43 批](2026-12-15-43-erdos-664-block-design.md)所用容器递归常数依赖一致度 r，难以在 r 增长时控制。[第 45 批](2026-12-15-45-cube-hitting.md)解决了同时击中相交集合的概率估计，本批推进其中的容器环节。

## 做了什么

按 [Campos 与 Samotij 论文第 3 节](https://arxiv.org/pdf/2408.06617v2#page=8)重写算法的数学证明。对 r≥1 且 0<p≤1/(8r²)，任一独立集 I 都有指纹 S，满足 S⊆I 且 |S|≤8r²p|U|。以 S 解码得到包含 I 的容器 C，其中原超边可被总权重至多 p|C| 的非单点边覆盖。解码器从 S 到 I 之间的任意子集都返回同一个 C。

[推导](../examples/hypergraph-containers/derivation.md)使用合法独立集数目作为递归量，用低层总权重控制指纹长度。另给出最多 (|U|+1)^⌊8r²p|U|⌋ 个容器的推论。[论文与 Lean 对照](../examples/hypergraph-containers/references.md)列出各步骤采用的估计。

## 实际验证

- Lean 分模块草稿、合成单文件均编译通过，初步追踪为 43 条声明、71 条直接依赖。
- Math Miner 固定 Lean 4.30.0 和项目 Mathlib 版本，25 个任务首轮通过。[6 项独立题面](../examples/hypergraph-containers/target-spec.lean)和 [6 个附加检查](../examples/hypergraph-containers/statement-check.lean)通过，严格依赖与预检一致。
- 已核对传递公理，逐模块重放 4 个项目模块。对原运行检查归档和文件清单通过。未运行 Comparator。

## 限制

本例给出存在性证明，未提取可执行容器枚举程序。仅凭一般容器定理不能保证容器严格变小，尚须结合点线结构推导收缩率。

## 归档核对

下表由日志工具离线核对归档后生成。此步骤不运行 Lean。

| 案例 | 任务数 | 验收目标与回执 | 证明 | 文件清单 |
| --- | ---: | ---: | --- | --- |
| [hypergraph-containers](../examples/hypergraph-containers/README.md) | 25 | [6](../verified/hypergraph-containers/receipt.json) | [Lean](../verified/hypergraph-containers/Solution.lean) | [已核对](../verified/hypergraph-containers/manifest.json) |

本表共 1 个案例，6 项验收目标。

<!-- math-miner-snapshot-v1 {"docs":"d2b0b6b9bbad242baa3b83b8b3972e75e1e848153ab06ec0a7ddf2fee9f46274","examples":"67bd0dc0b3614f114124406775706ad82001b0df524a4a22c16fd47143d4952e","indexes":"f6e3bc64268bcac6be9fe00a102e96fab2b40a8974dc92317aec863fc1a6d3c3","math_miner":"3887b36f0a2d0436f7838e626dbb93f8f9fd467aa0d8f8addf8ece7864a15f90","root":"81289298eae80a32e33bed52ae1939d9b08938d364104c17b7e6e5ea206b0953","scripts":"e5d061e7df28822490162c238e67a6f3300c9324165a7d05596f74b1cfdf13ce","tests":"7d21a413a05e90a5de1d8e0c0b1fff65f9921bbb1493ed0b4272e33a32c12bb4","updates":"1be692676081396df6e52bf0637a2388ff7cce30143ff5e7ebe04a9db91c2c86","verified":"395415bb580e611bd45e54e80f3298c5788c53598401275e05d3b6ec471f966c"} -->
