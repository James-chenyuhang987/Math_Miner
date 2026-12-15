# 2026-12-15 · 56 · 精确首项常数的空环境重放与源码恢复

[第 53 批](2026-12-15-53-erdos-732-sharp.md)首次合并射影平面、整数分拆与 PNT+ 素数定理。此次使用不含构建缓存的项目副本，复核这条较长的导入链。

## 整案复现与 Lean 重放

- 从固定的 [PNT+ 提交](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/80c12dfd932e99874e004d65537c57ef6421ff2b)按[锁文件](../examples/erdos-732-sharp/sources.lock.json)恢复八个模块。只复用 Lake 依赖，旧项目构建复制项为空，复制字节数为零。
- 先前按依赖深度调度，复核采用计划顺序，均使用两个工作槽。22 个任务的完成顺序发生变化，14 项独立题面通过整案验收。重新对照[证明](../verified/erdos-732-sharp/Solution.lean)、[回执](../verified/erdos-732-sharp/receipt.json)和 [38 条依赖记录](../verified/erdos-732-sharp/dependencies.json)，三份文件均逐字节一致。
- 从空环境执行 `replay-imports`，耗时 700.50 秒。对照[运行报告](../docs/replay-imports-results.json)中的成品、回执与本机 Solution.olean 的三项 SHA-256，均一致。再次核对运行、清单、30 个本地证明项和依赖记录通过。

## 网络与离线恢复

另在临时副本中直接逐文件下载，取回 4 个模块后遇到网络超时。从同一提交的源码包按目录补回其余 4 个模块，再次取回时 8 个模块全部命中缓存。在另一个空缓存副本上只使用该源码包恢复 8 个模块也通过了摘要核对。将实测恢复步骤写入[案例说明](../examples/erdos-732-sharp/README.md#验收与复现)。

## 限制

此次未增加数学目标。题面和公理在整案验收中核对。导入闭包重放仍使用 Lean 4.30.0 内核，未使用 Comparator 或独立内核。运行范围与时间见[复核记录](../docs/replay-imports.md)。

## 归档核对

下表由日志工具离线核对归档后生成。此步骤不运行 Lean。

| 案例 | 任务数 | 验收目标与回执 | 证明 | 文件清单 |
| --- | ---: | ---: | --- | --- |
| [erdos-732-sharp](../examples/erdos-732-sharp/README.md) | 22 | [14](../verified/erdos-732-sharp/receipt.json) | [Lean](../verified/erdos-732-sharp/Solution.lean) | [已核对](../verified/erdos-732-sharp/manifest.json) |

本表共 1 个案例，14 项验收目标。

<!-- math-miner-snapshot-v1 {"docs":"4a19a93ab98defea03da9f3f16bf8e79d30f986965b160857c0f7ffa8c0b5cda","entries":"64356d9172cef5aa35b154915779e53cc2167357264649c783dfbd88238e039d","examples":"23ddb4bd4528c91ef537eee240859ab96fdea0efe107cc607330de7093cf1966","indexes":"8faa1ccaa70203371cefb228bbba85cee001dfce838a5f969591bc9e3b984285","math_miner":"1ca7fd3c1592ef4293e30acd1967893972b6cb77fa5b68aadc10cb56794f87f2","root":"81f53563b5f1589997ee44b03e40c1de3607b793c1a6d76fda711f11c829449f","scripts":"8378e158ec4a10a3351cfd9463e0d38932159f87a391dc89197d4015e0dc0853","tests":"20c13e28e178a4dcafd30d80101c8ee57d19936142b4beb84ca032291c7ea33f","updates":"70f85f132ce8359969980a9e8e299bf7b28de21150f22cf7cdbbd78e928f8d56","verified":"ea9ba81e427a17e8b06c0854e76ada6c6186943b483a6351f90bdc2c70fef353"} -->
