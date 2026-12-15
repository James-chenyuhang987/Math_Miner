# 点线系统的容器如何逐轮缩小

[独立题面](target-spec.lean) · [逐步推导](derivation.md) · [执行图](PROOF_GRAPH.md) · [来源与复用](references.md)

设有限点集 $U$ 有 $N$ 个点，直线族 $(L_j)_{j\in J}$ 满足三条条件。

1. 任意两条不同直线至多有一个公共点。
2. 任意子集 $X\subseteq U$ 满足 $\sum_j|X\cap L_j|\ge q|X|$。
3. $|J|\le 2q^2$。

给定正整数 $q,r$ 和实数 $z\ge8r^2$，要求 $2rz^r\le q$。我们要用少量小集合覆盖所有在每条直线上都少于 $r$ 个点的集合。

## 结论

取 $w=\lfloor64r^3q/z\rfloor$。

- `LineBox.one_step` 证明，当 $N>8rq$ 时，存在至多 $(N+1)^w$ 个容器，每个容器大小都至多为 $N/2$。
- `LineBox.cascade` 证明，若 $N\le 8rq\cdot2^t$，则至多 $(N+1)^{wt}$ 个大小至多 $8rq$ 的容器就足够。

这里的覆盖指每个符合线交数条件的集合都完整包含在某个容器里。容器自身可以有一条线包含至少 $r$ 个点。

## 核心估计

将所有共线的 $r$ 元子集作为超边。每一轮令 $h=N/(8q)$，$p=r/(hz)$，使用 [Campos–Samotij 定理 A](../hypergraph-containers/README.md)。对容器 $C$，有一个覆盖超图 $G$，边大小至少为 2，总权重不超过 $p|C|$。

一条直线在 $C$ 中有 $s$ 个点。若 $s\ge h$，则其中给定的 $a$ 元覆盖边至多属于 $(r/s)^a$ 比例的 $r$ 元子集。要覆盖该线的全部 $r$ 元子集，就至少需要 $s/(hz^r)$ 的权重。每条覆盖边最多被一条直线用到，因此

$$
q|C| \le \sum_j |C\cap L_j|
\le |J|h+p|C|hz^r
\le qN/4+q|C|/2.
$$

整理即得 $2|C|\le N$。每一轮的指纹长度上限 $\lfloor8r^2pN\rfloor=w$ 都一样，这使得容器总数可以逐轮相乘。

## 验收与复现

从上游归档提取 3 项声明和它们的证明依赖。执行图含 17 条声明，11 个任务首轮通过，5 项独立题面与 [6 个附加检查](statement-check.lean)通过。严格追踪的 16 条直接依赖与预检相符。Lean 4.30.0 核对了传递公理，并逐模块重放 5 个项目模块。未运行 Comparator。

[Lean 成品](../../verified/line-containers/Solution.lean) · [验收回执](../../verified/line-containers/receipt.json) · [实际依赖](../../verified/line-containers/dependencies.json) · [公理](../../verified/line-containers/axioms.log) · [文件清单](../../verified/line-containers/manifest.json)

从项目根目录执行以下命令。首条 Python 命令可单独离线核对归档。整案复现时请使用新的运行目录。

```sh
P=examples/line-containers
R=.math-miner/line-containers-replay
A=verified/line-containers
python3 -m math_miner check-archive "$P" "$A" --require-manifest
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P/proofs" --jobs 2 --order depth
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```
