# Erdős 1942 · 整数分拆的递推与对数渐近

令 $p(n)$ 为正整数多重集的总和为 $n$ 的方案数。取 $C=\pi\sqrt{2/3}$。这个独立 Math Miner 案例证明了

$$
\lim_{n\to\infty}\frac{\log p(n)}{\sqrt n}=C.
$$

更具体地，对每个 $n\ge1$ 都有 $p(n)<\exp(C\sqrt n)$。对每个 $\varepsilon>0$，存在 $A>0$，使所有自然数 $n$ 满足 $p(n)>\exp((C-\varepsilon)\sqrt n)/A$。

[Erdős 1942 年论文第 437–438 页](https://www.renyi.hu/~p_erdos/1942-02.pdf#page=1)的公式 (2)–(5) 给出这条路线。第 437 页印刷的初值 $p(0)=0$ 与递推取 $n=1$ 的结果冲突。本例从分拆的定义证明 $p(0)=1$，另检查了 $p(1)=1$、$p(2)=2$ 及越界项。详见[校对记录](references.md)。

[共点直线列表的后续案例](../erdos-733-pencil/README.md)证明这一子族在 $n+1$ 个点上恰有 $p(n)$ 种列表，从而得到全直线计数的下界常数 $\pi\sqrt{2/3}$。

## 证明的关键步骤

1. **删除和放回部件。** 含至少 $k$ 个大小为 $j$ 的部件的分拆，与 $n-kj$ 的分拆双射。依重数分层，得到 $np(n)=\sum_{k,j\ge1,\,kj\le n}j p(n-kj)$。
2. **比较递推。** 将递推除以 $\exp(c\sqrt n)$，每个非零项的权重是 $j\exp(c(\sqrt{n-kj}-\sqrt n))$。记权重总和为 $M(c,n)$。边界 $kj=n$ 恰好用到空分拆。
3. **上界。** 令 $\beta=C/2$，有 $\beta^2=\sum_{k\ge1}k^{-2}$。固定 $k$ 后，权重和至多为 $G(\beta k/\sqrt n)$，其中 $G(x)=e^{-x}/(1-e^{-x})^2\le1/x^2$。对 $k$ 求和得 $M(C,n)<n$，由强归纳得到上界。
4. **补全原文略去的下界。** 当 $0<c<C$ 时，取 $c/2<b<\beta$、$r=c/(2b)$、$\delta=1-r^2$。在 $kj\le\delta n$ 时按平方差比较根号，在另一段单独估计指数尾项。固定正整数 $k$ 的权重和除以 $n$ 至少为

$$
\frac{e^{-bk/\sqrt n}-4 e^{-b\delta\sqrt n/2}}{b^2 k^2}.
$$

先取一个有限的 $k$ 集合使 $\sum 1/(b^2 k^2)>1$，再令 $n$ 趋于无穷。这给出 $M(c,n)>n$ 最终成立。用一个正常数控制有限前缀，再沿递推归纳，得到统一下界。

[逐步推导](derivation.md) · [依赖图](PROOF_GRAPH.md) · [独立题面](target-spec.lean) · [附加例子](statement-check.lean)

## 验收和复现

40 个数学节点、44 条声明、26 个任务。任务均首轮通过。[10 项验收目标](../../verified/partition-growth/receipt.json)和 6 项附加例子均通过。预检的 [66 条引用](../../verified/partition-growth/dependencies.json)与成品一致，使用标准三公理。未运行 Lake Comparator。这里没有证明分拆数相对误差渐近或首项乘法常数。

[Lean 成品](../../verified/partition-growth/Solution.lean) · [公理审计](../../verified/partition-growth/axioms.log) · [4 个模块重放](../../verified/partition-growth/leanchecker-modules.log) · [归档清单](../../verified/partition-growth/manifest.json)

```sh
P=examples/partition-growth
R=.math-miner/partitions-run
A=.math-miner/partitions-export
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner discover "$R" "$P"/proofs
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --order depth --keep-going
python3 -m math_miner export "$P" "$R" "$A" --leanchecker
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```
