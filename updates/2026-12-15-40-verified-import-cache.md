# 2026-12-15 · 40 · 在一次计划加载中复用已核对的上游声明

## 重复核对的来源

[第 11 批](2026-12-14-11-verified-imports.md)支持从旧案例提取声明。随着 #733 逐批复用早期引理，[第 39 批](2026-12-15-39-erdos-733-dense.md)的 10 个直接上游又互相引用。把每条路径都走到底，一次加载会反复核对最初的上界归档 256 次，共核对 575 次。

[Plan](../math_miner/plan.py)现在把临时表传给本次加载涉及的上游计划。[导入检查](../math_miner/archive.py)按来源目录、归档目录和有序声明 ID 区分提取结果。每次引用都检查路径、循环、版本和两份摘要。下次构建计划会重新读取文件。已冻结运行的输入检查保持原样。

## 数据与复现

- [五组对照](../docs/imports.md)覆盖第 31、36、37、38、39 批。最后一个案例加载用时的三次中位数由 1.3334 秒降至 0.0364 秒。所有案例的模块名与字节合并摘要逐一相同。计时只覆盖 Python 加载计划。
- [对照脚本](../scripts/benchmark_imports.py)分别按每条边和每次顶层加载分配临时表，复现了[原始测量](../docs/import-benchmark.json)中每个上游的核对次数及模块摘要。
- [8 项导入与追踪测试](../tests/test_import_trace.py)和全部 74 项回归测试通过。覆盖第二次引用摘要错误、不同声明选择与顺序、下次加载前回执被改写、循环、版本冲突与冻结输入。

## 真实案例复核

另建只含项目文件的副本，复用固定版本的 Lake 依赖，旧的项目构建复制 0 字节。重编译 13 个支持模块，按计划顺序用两个工作槽重放第 39 批的 22 个任务，15 项独立题面与内核验收通过。与原先按依赖深度执行的[成品](../verified/erdos-733-dense/Solution.lean)、[回执](../verified/erdos-733-dense/receipt.json)和 [80 条依赖记录](../verified/erdos-733-dense/dependencies.json)逐字节一致。归档清单及冻结输入核对通过。

本批未改变数学结论，未运行 Comparator。复用限于单次解析，假定读取期间文件保持稳定。空环境导入重放的结果另记。

<!-- math-miner-snapshot-v1 {"docs":"838ac668abb45b28d0da6639a873a9b9b67a20fcfc1fc642cb47fbf9d98a1a06","examples":"52ef5bdef6bb76fdf6e819554ba7896e179888444ed738516cb9422705f030e3","indexes":"b4f5df972ca9adfa7c4266a12aa8f75de3b15ae0d64f061b776392454edfe0fa","math_miner":"3887b36f0a2d0436f7838e626dbb93f8f9fd467aa0d8f8addf8ece7864a15f90","root":"7e175279bc7f1187b5781949dfc9a93314d4a13fff6f81dbbc25ca2ddb0e4f72","scripts":"394971576dc4ab2572ecdc2301058828b940229eb8d52a0df828509a14988603","tests":"04d1faa98fa817a8003496e437fbafedca2eefd2a394741e8faf25e1e7b992d8","updates":"bc1032372793efa636f8d58d24c329b2568da6383118830e3bd459d64ebe67bc","verified":"e1f990bad5ba9e8a21c86711563e04bf20a26c8003873dbb70821e83a1bf6de8"} -->
