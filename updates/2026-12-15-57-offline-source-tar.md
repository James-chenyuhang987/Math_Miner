# 2026-12-15 · 57 · 直接从固定提交的源码包恢复 Lean 模块

[第 56 批](2026-12-15-56-erdos-732-sharp-replay.md)遇到逐文件下载超时。原先需要展开整个 GitHub 源码包后再指定目录。现在可以直接给 [fetch 命令](../math_miner/__main__.py)提供本地 tar 包。见 [#732 的复现步骤](../examples/erdos-732-sharp/README.md#从-github-源码包恢复模块)。

## 改动

[来源管理](../math_miner/sources.py)按仓库名、完整提交号、目录前缀和单独指定的上游路径定位文件。读取时跳过无关文件，拒绝匹配路径下的链接、重复条目和超限文件。按原有规则核对上游源码、执行锁定的文本变换、再核对结果。只将校验通过的内容写入缓存，不按压缩包内的路径展开文件。

`--from-tar` 可重复指定以支持多个上游，与 `--from-dir` 互斥。缓存中摘要匹配的模块继续复用。使用本地来源时不会自动改为在线下载。

## 实际验证

- 仅使用[第 53 批](2026-12-15-53-erdos-732-sharp.md)的 [PNT+ 锁文件](../examples/erdos-732-sharp/sources.lock.json)与对应源码包，从空缓存取回 8 个模块，二次运行全部命中。逐字节对比了按目录导入的缓存。
- 将干净副本分别与按依赖深度和按计划顺序验收的两个运行目录比对。归档、运行、输入、14 个目标、38 条直接引用和文件清单核对通过。
- [来源专项测试](../tests/test_replay_sources.py)覆盖多来源、缺件、损坏、重复路径、超限、链接、断点恢复和摘要不符。7 项锁定来源测试及完整的 100 项测试均通过。

## 限制

按 GitHub 完整提交号的源码包目录结构查找文件。任意改名或重排目录的包可能需要使用 `--from-dir`。文件摘要核对不替代数学证明验收。本批没有修改证明或额外运行 #732 的空环境重放。

<!-- math-miner-snapshot-v1 {"docs":"4a19a93ab98defea03da9f3f16bf8e79d30f986965b160857c0f7ffa8c0b5cda","entries":"c3166a6fe05b5df5a4347e047b9c53f9d793c6738ac7c97fa38d06f11b456243","examples":"25288cc44ab7c93c966056b4df0c87f2b51b56d76b334cb837221be8fcf784c8","indexes":"8c5b56b29d0225bdd2af8d8fa803806d4562af9604fe685e560d0d4c9c8ac6f3","math_miner":"2805c5c25e0db1a31f47c9b1b68b9c3f52da38440ab297dc9e781c8a27d1dfc7","root":"d07ef01ce2efb2cfee10c671e41c7e1858b73ae2480cbe62ea266e0043d00890","scripts":"8378e158ec4a10a3351cfd9463e0d38932159f87a391dc89197d4015e0dc0853","tests":"2f0cade92cdfb76d4c73ed2329ce1c71af59c1c33da1668b720040564c6a0689","updates":"48f9aa24963fac0bb8c7d9848069f810f757899df29f3a7f4bf7d4be95a1fbe5","verified":"ea9ba81e427a17e8b06c0854e76ada6c6186943b483a6351f90bdc2c70fef353"} -->
