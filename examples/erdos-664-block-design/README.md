# Erdős #664 · 完整设计的反例和定量下界

[独立题面](target-spec.lean) · [原论文路线](paper/notes.md) · [原论文依赖图](paper/PROOF_GRAPH.md) · [本地推导](derivation.md) · [Lean 执行图](PROOF_GRAPH.md) · [来源与许可](references.md)

一个完整设计由 $n$ 个点和 $m$ 个块组成，每对不同点恰好共属一个块。击中集是与每个块都有公共点的点集。能否在每个块都很大的条件下，找一个击中集，使它与每个块的交点数都被同一个常数控制？

## 结论

**任给固定的 $0<c<1$，这样的常数都不存在。** 对任意给定的整数 $N$，可以找到 $N<n\le m<2n$ 的完整设计，每个块的大小都严格超过 $c\sqrt n$。给定任意击中集 $B$，总有一个块 $A_i$ 满足

$$
|B\cap A_i|>N,\qquad
|B\cap A_i|>\left(\frac{\ln n}{10000}\right)^{1/3}.
$$

这两个不等式能由同一块见证。这里的量词是存在任意大的规模，没有指定所有充分大的整数 $n$ 都能实现，也没有覆盖 $c=1$。

| 结论 | 对应 Lean 声明 |
| --- | --- |
| 给定素数阶和交数阈值的有限构造 | `Design664.prime_design` |
| 同时强制交数超过任给常数与显式增长函数 | `Design664.all_density` |
| 显式立方根下界 | `Design664.cube_bound` |
| 固定系数的完整设计与部分设计反例 | `Design664.no_bound`、`Design664.no_partial_bound` |
| Formal Conjectures 完整设计变体与主命题 | `Design664.block_design`、`Design664.erdos_664` |

后续[对数除以二重对数的案例](../erdos-664-loglog/README.md)已用新的容器与概率估计验证 Nie 定理 1.2，交数下界提高到 $\ln n/(50\ln\ln n)$。下文保留本案例的原有证明范围。

## 与两篇论文和已有证明的关系

[Alon 的部分设计构造](../erdos-664/README.md)要求不同块至多相交一点，逐线独立删点可以实现系数 $2/5$ 和 $0.1\log_2 n$ 的交数下界。但这样可能让一对点失去共同所属的块。完整设计需要在所有线上保留同一批点。

[Nie 定理 1.2](https://arxiv.org/pdf/2609.07736v1#page=1)在系数 $0.6$ 时给出 $\log n/(100\log\log n)$ 的下界。本文的立方根下界在该系数时较弱。原论文涉及的有效容器定理和 Janson 不等式等尚未按其原参数完成移植，详见[原论文路线](paper/notes.md)。

[Mira Leung 的 Lean 证明](https://github.com/miraleung/formal-conjectures-proofs/tree/1c0bc1e398939d7f6bb512efbb0c844a60a33041/erdos-664-block-design)使用加权容器和不相交的直线交集，给出系数 $1/4$ 的固定常数反例。我们从固定提交提取射影平面、容器和有限计数引理。本案例自己证明多轮抽样估计、容器参数的定量控制、点集选择及后续结论。没有直接导入该项目的最终定理。

## 为什么能把系数推到任意接近 1

取整数 $k\ge2$ 和素数 $q\ge2^{4096k^3}$。在 $q$ 阶射影平面上，把每个点复制成 $2k$ 个带标签的点，遍历这些点的全部子集。忘掉标签，得到公共点集 $R$。这与独立取 $2k$ 次随机半集，再求并集相同。

1. **保住大块。** 一条线 $S$ 若遗漏了至少 $|S|/k$ 个点，就至少有 $2|S|$ 个标签位必须全为零。遗漏集至多有 $2^{|S|}$ 种选择，所以该线失败的比例至多为 $2^{-|S|}$。所有线合计的失败比例小于一半。
2. **排除交数过小的击中集。** 每条线至多取 $k$ 个点的集合，都包含在某个小容器 $C$ 里。每个容器可选出 $\lfloor q/(50k)\rfloor$ 条线，其与 $C$ 的交集两两不交且各含至多 $12k$ 个点。每个交集至多涉及 $24k^2$ 个标签位，全部漏选的概率至少为 $2^{-24k^2}$。对选中的线用乘积公式，再对容器取并集界。
3. **选出公共点集。** [容器参数的递归估计](derivation.md)保证第二种失败的比例也严格小于一半。因此存在同时避免两种失败的样本。把所有直线与同一个 $R$ 相交即可保住点对的唯一覆盖。令 $m=q^2+q+1$，$n=|R|$，双计数给出 $(k-1)m<kn$，每个块都超过 $(1-1/k)\sqrt n$ 个点。
4. **消去 $q$。** 用 Bertrand 定理在给定阈值与其两倍之间选素数，得到 $\ln n<10000k^3$。先选 $k$ 大于 $1/(1-c)$ 且至少为 $N$，就得到开头的结论。常数 4096 与 10000 只用于给出足够的余量。

## 小例子

设 $k=2$，考虑一条含两个点的测试集合。每点有四个标签，共 $2^8=256$ 个样本。至少遗漏一点的有 $16+16-1=31$ 个，比例不超过 $1/4$。这个[有限枚举](statement-check.lean)检查了遗漏事件的边界。完整设计反例由存在性证明给出，未枚举巨大的射影平面。

## 验收与复现

执行图中有 56 个数学节点和 55 条 Lean 声明，其中 9 条复用，4 条衔接，42 条新声明。29 个任务首轮通过，16 项独立题面与 8 个附加例子均通过。严格追踪的 87 条直接依赖与草稿预检一致。使用 Lean 4.30.0，Mathlib 固定在 `c5ea00351c28e24afc9f0f84379aa41082b1188f`。逐个重放 5 个项目模块，并检查传递公理。未运行 Comparator。

[Lean 成品](../../verified/erdos-664-block-design/Solution.lean) · [验收回执](../../verified/erdos-664-block-design/receipt.json) · [实际依赖](../../verified/erdos-664-block-design/dependencies.json) · [公理](../../verified/erdos-664-block-design/axioms.log) · [文件清单](../../verified/erdos-664-block-design/manifest.json)

后续在原验收目录上通过了[空环境导入重放](../../docs/replay-imports.md)，三份文件摘要见[复核报告](../../docs/replay-imports-results.json)。

从项目根目录执行。仅查看归档可只用第一条 Python 命令。准备新运行时，要先用 `fetch` 取得固定上游模块。已经有对应的原始 `Proof.lean` 时，可以给 `fetch` 加 `--from-dir` 并指定包含该文件的目录。

```sh
P=examples/erdos-664-block-design
R=.math-miner/block-design-replay
A=verified/erdos-664-block-design
python3 -m math_miner check-archive "$P" "$A" --require-manifest
python3 -m math_miner plan "$P/paper" --paper-only
python3 -m math_miner fetch "$P"
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P/proofs" --jobs 2 --order depth
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```
