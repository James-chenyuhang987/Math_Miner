# 同一计划内复用已核对的导入

在[第 39 批](../updates/2026-12-15-39-erdos-733-dense.md)的证明图中，最后的案例直接引用了 10 个已验收的上游案例，其中一些又互相引用。原来的递归加载会反复走到同一个源头。仅最早的 #733 上界就要核对 256 次。

[计划加载](../math_miner/plan.py)现在为每次顶层调用分配一张临时表，同一次递归中的上游计划共享它。[导入解析](../math_miner/archive.py)以来源目录、归档目录和有序的声明 ID 列表为键，保存已核对的导入信息和 Lean 源码字节。第一次核对成功后，其他路径可以直接取回同一份源码。声明集合或声明顺序不同会重新提取。

每处引用都要检查格式、本地文件遮蔽、真实路径、循环、Lean 和 Mathlib 版本、原始成品摘要与提取结果摘要。下一次加载计划时会重新检查归档。已准备好的运行仍然按冻结输入核对文件。单次加载假定输入在读取期间稳定，不提供整个目录的原子快照。

## 实测

下表是 macOS arm64、Python 3.14.7 上每个案例三次独立创建计划的中位数。[原始记录](import-benchmark.json)同时列出各来源的核对次数、每次用时和生成模块的合并 SHA-256。五个案例改动前后的摘要逐一相同。

| #733 案例 | 逐路径核对次数 | 单次加载共享后 | 原用时 | 新用时 |
| --- | ---: | ---: | ---: | ---: |
| [无例外点](../examples/erdos-733-degree-two/README.md) | 35 | 6 | 77.1 ms | 20.0 ms |
| [少量例外点](../examples/erdos-733-sparse/README.md) | 71 | 7 | 154.5 ms | 22.4 ms |
| [网格](../examples/erdos-733-grid/README.md) | 143 | 8 | 309.9 ms | 26.4 ms |
| [平移拼接](../examples/erdos-733-sum/README.md) | 287 | 9 | 640.6 ms | 31.1 ms |
| [剩余列表](../examples/erdos-733-dense/README.md) | 575 | 10 | 1333.4 ms | 36.4 ms |

计时只覆盖 Python 加载计划。每次从磁盘读取项目文件，系统文件缓存与机器负载会影响结果。生成摘要、运行 Lean、构建依赖与验证证明的时间均未计入。

## 复现

从仓库根目录运行。第一条命令只使用 Python 标准库和项目文件，可以离线运行。第二条命令包含 Lean 测试，需要安装项目固定的工具链。

```sh
python3 -m scripts.benchmark_imports \
  examples/erdos-733-degree-two examples/erdos-733-sparse \
  examples/erdos-733-grid examples/erdos-733-sum examples/erdos-733-dense
python3 -m unittest discover -s tests -p test_import_trace.py -v
```

[计时脚本](../scripts/benchmark_imports.py)的对照组在每条导入边重新分配临时表，复现原先的遍历方式。实验组使用默认实现。每组重复加载，核对次数不稳定或两组生成的模块摘要不一致会报错。[回归测试](../tests/test_import_trace.py)还覆盖修改第二处引用的摘要、修改上游回执和按不同声明列表提取等情况。
