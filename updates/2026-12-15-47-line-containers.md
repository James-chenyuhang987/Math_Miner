# 2026-12-15 · 47 · 线交数受限集合的容器收缩与总数

[第 46 批](2026-12-15-46-hypergraph-containers.md)为每个容器提供了覆盖证书。在两线至多相交一点的条件下，每条至少含两点的覆盖边只能用于一条直线。本批利用这一限制控制容器大小。

## 主要变化

对线数至多 2q² 且每个子集 X 有至少 q|X| 个点线关联的系统，给定正整数 r、q 和满足 8r²≤z、2rz^r≤q 的实数 z。若点数 N>8rq，则所有每线少于 r 个点的集合都可装进至多 (N+1)^w 个大小至多 N/2 的容器，其中 w=⌊64r³q/z⌋。若 N≤8rq·2^t，则迭代 t 轮可用至多 (N+1)^(wt) 个大小至多 8rq 的容器。详见[单线估计及迭代](../examples/line-containers/derivation.md)。

## 实际验证

以分模块草稿检查组合数不等式、覆盖权重和迭代，随后改用从正式归档提取的模块。单文件预检含 17 条声明，3 条复用。Math Miner 固定 Lean 4.30.0 与项目 Mathlib，11 个任务首轮通过。[5 项独立题面](../examples/line-containers/target-spec.lean)、[6 个例子](../examples/line-containers/statement-check.lean)通过，16 条直接依赖与预检一致。核对传递公理，逐模块重放 5 个项目模块，归档、清单和原运行核对通过。

## 限制

尚未将此处的容器计数与[第 45 批](2026-12-15-45-cube-hitting.md)的概率界合并。直线族必须满足指定的交点数及关联下界。未运行 Comparator。

## 归档核对

下表由日志工具离线核对归档后生成。此步骤不运行 Lean。

| 案例 | 任务数 | 验收目标与回执 | 证明 | 文件清单 |
| --- | ---: | ---: | --- | --- |
| [line-containers](../examples/line-containers/README.md) | 11 | [5](../verified/line-containers/receipt.json) | [Lean](../verified/line-containers/Solution.lean) | [已核对](../verified/line-containers/manifest.json) |

本表共 1 个案例，5 项验收目标。

<!-- math-miner-snapshot-v1 {"docs":"d2b0b6b9bbad242baa3b83b8b3972e75e1e848153ab06ec0a7ddf2fee9f46274","examples":"be4423812467892d1847054c87dcbe637d95c7e93838f9c2f2a6098c7e037bdc","indexes":"68583d2b64da5772e85f4e16da46cce967dc3642d4213f6a1cb4deeed3e6ca36","math_miner":"3887b36f0a2d0436f7838e626dbb93f8f9fd467aa0d8f8addf8ece7864a15f90","root":"11ae1bf30bd7d4582ea1765adad3af06f9abff9ef2f4a3c576f69cd236b7a0ee","scripts":"e5d061e7df28822490162c238e67a6f3300c9324165a7d05596f74b1cfdf13ce","tests":"7d21a413a05e90a5de1d8e0c0b1fff65f9921bbb1493ed0b4272e33a32c12bb4","updates":"ec23b81a3e7776e109f2c7e78bfb2ad48c771cb4b7cd51ed4902c4278ebe32cd","verified":"cf13936442aa327b0ee6c7e36ce17e0de55a2c2a59adb2ef6823604d4222c1fe"} -->
