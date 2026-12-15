# Erdős #664 · 完整设计的对数除以二重对数下界

[独立题面](target-spec.lean) · [原文路线](../erdos-664-block-design/paper/notes.md) · [本地推导](derivation.md) · [执行图](PROOF_GRAPH.md) · [参考资料与许可](references.md)

在一个有 $n$ 个点和 $m$ 个块 $A_i$ 的设计中，每两个不同点恰好属于一个公共块。若 $B$ 与每个块都有公共点，称它是击中集。

## 已验收的结论

**对任意固定 $0<c<1$ 和整数 $N\ge0$，存在 $N<n\le m<2n$ 的完整设计，每块大小都超过 $c\sqrt n$，且每个击中集都与某块相交超过 $\ln n/(50\ln\ln n)$ 个点。** 同一块的交数还超过 $N$，且 $\ln\ln n>0$。以下版本分开核对。

| Lean 声明 | 具体内容 |
| --- | --- |
| `Log664.nie` | [Nie 论文定理 1.2](https://arxiv.org/pdf/2609.07736v1#page=1)的量词和常数。任给 $N$，有 $n\ge N$，块大小超过 $0.6\sqrt n$，每个击中集与某块至少相交 $\ln n/(100\ln\ln n)$ 个点 |
| `Log664.fixed` | 取任意固定 $c<1$，分母系数为 50，交数为严格下界 |
| `Log664.near_full` | 取 $b=\max(c,1-17/\ln\ln n)$，同时保证 $bm<n$ 与每个块大小超过 $b\sqrt n$ |
| `Log664.build` | 在指定素数区间内逐阶构造完整设计，交数超过参数 $k$ |

例如，先指定 $c=0.99$，再给定希望超过的规模 $N$，同一存在性证明适用。[附加检查](statement-check.lean)直接代入该系数。这里证明的是能取任意大的规模，未保证每个充分大的整数 $n$ 都能实现，也没有取 $c=1$。不主张结果的首创性。

## 为什么可以改进立方根下界

[先前的证明](../erdos-664-block-design/README.md)用互不相交的轻线交集做独立试验，并使用随一致度快速变大的容器参数。以下三份已验收的结果使这两处估计都可以改进。

1. [超图容器定理 A](../hypergraph-containers/README.md)给出小指纹和小权重覆盖。
2. [点线系统的计数](../line-containers/README.md)利用不同两线至多相交一点，证明每轮容器至少缩小一半，直至点数至多为 $8(k+1)q$。
3. [布尔立方的击中概率](../cube-hitting/README.md)允许样本事件相互依赖，只需检查每一条线的邻居数、两线共用的位数和单线的位数。

## 从有限计数到二重对数

选整数 $s\ge2$，使 $1-1/s>c$ 且 $s\ge N$。令 $k=2^{8s}$，由 Bertrand 定理取 $k^{24k}<q\le2k^{24k}$ 的素数。在 $q$ 阶射影平面的每一点放置 $2s$ 个独立的公平位，至少有一位为 1 就保留该点。所有直线限制到同一个点集 $R$，令 $n=|R|$、$m=q^2+q+1$。

**大块。** 复用[第一个完整设计案例](../erdos-664-block-design/derivation.md)的遗漏计数。某条线遗漏至少 $1/s$ 比例的样本总数小于全部样本的一半。

**低交数击中集。** 任何与每条线相交至多 $k$ 个点的集合都落在某个容器中。取 $r=k+1$、$z=k^{20}$，至多 $k^3$ 轮收缩后，每个容器大小至多为 $16kq$，容器数量 $M$ 满足 $\ln M\le q/k^8$。

对固定容器 $C$，至少 $q^2/2$ 条轻线与 $C$ 相交至多 $64k$ 个点。每条轻线涉及至多 $128ks$ 个标签位，任意两条至多共用 $2s$ 个标签位。一条轻线至多与 $64k(q+1)$ 条其他轻线共用标签位。令 $p=1/(qk^4)$。局部相关量满足所需上界，因而

$$
\Pr(C\cap R\text{ 击中全部直线})\le \exp(-q/(4k^4)),\qquad
M\exp(-q/(4k^4))<1/2.
$$

两类失败事件合计概率严格小于 1，存在合格的 $R$。每个击中集都与某块相交超过 $k$ 个点。又有 $q<n\le m$、$\ln n\le50k\ln k$ 和 $\ln\ln n\ge\ln k$，得到所述下界。进一步由 $\ln\ln n\le 3\ln k\le17s$ 得到随规模变化的系数。

## 验收与复现

Math Miner 逐项验收 15 项题面和 8 个补充例子。47 条声明中 14 条复用、3 条衔接、30 条新声明，23 个任务均首轮通过。严格追踪的 61 条直接依赖与预检一致。Lean 4.30.0 核对了传递公理，逐模块重放了 9 个项目模块。未运行 Comparator。

另在干净副本中按计划顺序重跑，成品、回执和依赖记录均与原验收逐字节相同。随后从空环境重放了 Solution 及所有导入，见[复核记录](../../docs/replay-imports.md#已实际复核的案例)。

先用 [sources.lock.json](sources.lock.json) 取回固定版本的几何模块。若本地已有锁定版本的原始 `Proof.lean`，可给下方 `fetch` 命令增加 `--from-dir` 并指定它所在的目录。

[Lean 成品](../../verified/erdos-664-loglog/Solution.lean) · [验收回执](../../verified/erdos-664-loglog/receipt.json) · [实际依赖](../../verified/erdos-664-loglog/dependencies.json) · [公理](../../verified/erdos-664-loglog/axioms.log) · [文件清单](../../verified/erdos-664-loglog/manifest.json)

从项目根目录执行以下命令。首条 Python 命令可单独离线核对归档。整案复现时请使用新的运行目录。

```sh
P=examples/erdos-664-loglog
R=.math-miner/erdos-664-loglog-replay
A=verified/erdos-664-loglog
python3 -m math_miner check-archive "$P" "$A" --require-manifest
python3 -m math_miner fetch "$P"
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P/proofs" --jobs 2 --order depth
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```
