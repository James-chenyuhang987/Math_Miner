# Lean 证明与验收回执

下表收录四次 Math Miner 验收生成的最终证明与回执。每份回执中的 `solution_sha256` 对应同一行的 `Solution.lean`。点击案例可查看论文出处、证明分解、第三方许可及复现命令。

| 案例 | 最终证明 | 验收回执 | 目标数 |
| --- | --- | --- | ---: |
| [#732 · 双边计数估计](../examples/erdos-732/README.md) | [Solution.lean](erdos-732/Solution.lean) | [receipt.json](erdos-732/receipt.json) | 4 |
| [#664 · 部分设计反例与对数下界](../examples/erdos-664/README.md) | [Solution.lean](erdos-664/Solution.lean) | [receipt.json](erdos-664/receipt.json) | 2 |
| [#733 · 线相容序列上界](../examples/erdos-733/README.md) | [Solution.lean](erdos-733/Solution.lean) | [receipt.json](erdos-733/receipt.json) | 3 |
| [#448 · 因子分布与原命题的否定](../examples/erdos-448/README.md) | [Solution.lean](erdos-448/Solution.lean) | [receipt.json](erdos-448/receipt.json) | 6 |

这些文件是验收时的快照。单独编译 `Solution.lean` 需要运行时生成的 `Reuse`、`Foundation` 等模块。首次克隆后，请从仓库根目录执行对应案例的 `prepare` 与 `replay` 命令。没有本地依赖缓存时，省略 `--reuse-dependencies` 及其参数。

例如，重建 #448 可以运行

```sh
python3 -m math_miner prepare examples/erdos-448 .math-miner/erdos-448-run
python3 -m math_miner replay .math-miner/erdos-448-run examples/erdos-448/proofs
```

原始案例与证明项保存在 [examples](../examples/) 中。各案例目录里的 `LICENSE.upstream` 记录了引用代码的来源及许可。
