# 2026-12-15 · 54 · 从每个归档的依赖记录复算声明与引用条数

[第 51 批](2026-12-15-51-catalog-replay-audit.md)将证明目录和重放报告纳入了日志核对。[第 53 批](2026-12-15-53-erdos-732-sharp.md)复用早期 #732 的归档时，发现其中的依赖统计可以单独过期。在临时副本中把[原依赖表](../verified/erdos-732/dependencies.json)的边数从 19 改为 0，旧版离线检查仍返回通过。

## 处理

[依赖分析](../math_miner/trace.py)与[离线归档核对](../math_miner/archive.py)共用可达性和计划范围的计算。读取已保存的依赖表时检查成品摘要、题面目标、声明全集、类型引用和边，复算直接引用数及从全部目标可达的声明数。循环、越出计划范围、未知或重复声明引用均会被拒绝。

[日志检查](../scripts/check_updates.py)在 `--archives` 模式报告全部正式案例的直接引用总数。[生成回执表](../scripts/record_update.py)时同样核对依赖文件，缺失时保持两份索引与详记不变。详见[用法](README.md#如何核对证明归档)。

## 实际验证

- 在上述临时副本重试，准确报出 `dependencies.json/edges` 不符。原始归档保持原样。
- 28 个正式归档、323 项验收目标、1,943 条直接引用全部核对通过。一个案例内声明间的同一条边只计一次，跨案例复用按各自的图分别计数。
- 重新运行 #732 精确计数的 `trace --strict`，输出与[原 38 条依赖记录](../verified/erdos-732-sharp/dependencies.json)逐字节相同。重新核对对应运行和清单通过。
- 全部 91 项测试通过，包含[归档测试](../tests/test_archive.py)和 35 项[日志测试](../tests/test_changelog.py)。

## 限制

这次没有新增数学结论。单独检查 JSON 只能确认内部一致性，不能从中还原 Lean 证明项。确认证明实际使用哪些引理，仍需运行[依赖追踪](../docs/voirilean.md#从归档复核依赖记录)。

<!-- math-miner-snapshot-v1 {"docs":"4c2ba05c97816fe31a0af5432318ff8ec7386fb242dba1fe57aa593d3df9e3b4","entries":"41970868e1b4b52b7010f46864de09d0f942cc16ed7f125ce7af3b2b620e9aa9","examples":"fce4d80c442c56ac0e2128c88b507a4d2fd985ac5f47c8e86771e30cc8edab17","indexes":"668dcff15b047ceaa661787dd071f06c6dfa1c3925033c569d3c1d512dce6c5f","math_miner":"1ca7fd3c1592ef4293e30acd1967893972b6cb77fa5b68aadc10cb56794f87f2","root":"d22f9f7a7143450dded9ac4a9883ff82c05e42e710282ffaa07329702690588c","scripts":"b7472d24f36f84ca488a984ca337cd8ba3645cc237023a1589a7fdc365ccd8b5","tests":"0cf50d855e2da257f69d72592dabe332cbc8c3d453433b996cf0112f30dfa95b","updates":"450677b585da12770770c733bf82c26fe9810e77a5d76d2da24a7f5da19523ed","verified":"ea9ba81e427a17e8b06c0854e76ada6c6186943b483a6351f90bdc2c70fef353"} -->
