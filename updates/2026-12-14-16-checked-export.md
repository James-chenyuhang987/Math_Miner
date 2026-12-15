# 16 · 由验收队列生成可校验的本地归档

2026-12-14

此前需要手动拷贝成品、历史和回执。若基础定义或论文摘录变动，单独核对证明项可能发现不了输入变化。现在可用一次命令完成导出。目标目录必须尚未存在，检查失败保留原运行，且不会发布半份输出。

```sh
P=examples/odd-sum
R=.math-miner/export-demo
D=.math-miner/export-demo-result
python3 -m math_miner demo "$R"
python3 -m math_miner export "$P" "$R" "$D" --leanchecker
python3 -m math_miner check-archive "$P" "$D" --require-manifest --run "$R"
```

## 核验范围

- `export` 与最终验收共用运行锁。读取已经完成的队列与验收回执，重新生成证明、编译和审计，严格检查真实引用和公理。可选 `--leanchecker` 按模块重放，并逐批核对实际回报的模块。使用工程冻结时的公理白名单，兼容仅依赖部分标准公理的目标。
- 导出前后核对当前案例和冻结输入。输出带摘要的 `manifest.json`，覆盖题面、基础定义、来源摘录、外部锁、复用模块及主要验收产物。检查被改动的文件时报告具体名称。历史保留步骤与耗时，去掉自由文本诊断并将 worker 改为本次匿名编号。
- `check-archive` 在有清单时自动核对，指定 `--require-manifest` 时拒绝缺少清单的旧格式。未下载的外部模块按锁中摘要核对并回报缺失个数。离线检查不编译，不证明任意来源回执的真实性。摘要清单需要可信的保存位置。另附的测试日志未参与证明清单。
- [#745 紧性归档](../verified/erdos-745-tightness/manifest.json)完成 40 个模块重放和 15 项题面验收。[6 项专项测试](../tests/test_release.py)覆盖基础定义和证明项变化、清单缺失、并发、损坏与中断。测试还验证原目录不可被覆盖。

[实现](../math_miner/release.py) · [离线比对](../math_miner/archive.py)
