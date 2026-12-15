# Erdős #733 · 平移拼接和网格反例的数量

[推导](derivation.md) · [依赖图](PROOF_GRAPH.md) · [独立题面](target-spec.lean) · [例子](statement-check.lean) · [文献与许可](references.md)

[四方向网格](../erdos-733-grid/README.md)给出一个完整列表，其任何实现都需要大量例外点。本案例把一个反例扩展为成族的反例。

令 $f(n)$ 为全部确定直线大小列表的种数。至少含三个配置点的线称为大直线。落在三条或更多大直线上的配置点称为例外点。令 $B(N,e)$ 计数在**每一种实现**中都要超过 $e$ 个例外点的完整列表。

## 平移拼接

给定任意两份大小分别为 $n,m$ 的配置，能平移其中一份，使两份配置没有公共点，且一方的任意确定直线都不经过另一方的点。选一个斜率避开两组点决定的斜率。沿这个方向平移，每个点撞上对方一条确定线的参数至多一个，排除有限多个参数即可。

拼接结果的线长多重集为两个输入多重集的和再加上 $nm$ 个 2。任一大直线都至少包含同一组的两个点，所以它只含那一组的点。固定其中一份列表和两个点数，输出能唯一恢复另一份列表。

例如把三点 $(0,0),(1,0),(2,0)$ 和三角形 $(0,0),(1,0),(0,1)$ 拼接。把三角形平移 $(10,3)$，就得到 12 条二点线与 1 条三点线。若只平移 $(0,1)$，会出现额外的共线关系，得到 6 条二点线和 3 条三点线。这两组小例子已用整数直线方程枚举，通用定理由 Lean 验证。

## 由一个网格得到整族反例

记 $M(X,t)=\sum_{x\in X}\max(x-t,0)$。对 $t\ge2$ 这个量在拼接时相加。取 $r$ 个网格点，可以让它们的列表贡献至少 $4r-6kt$，其中 $r\le k^2$。将另一份 $n$ 点列表的贡献下界记为 $b$。若

$$
2(n+r)+6kt<b+4r,
$$

则拼接后的每种实现都需要超过 $t^2$ 个例外点。可消去固定网格恢复输入，因此输入有多少种，输出至少也有多少种。

令 $n=\lfloor N/4\rfloor$，用其余点做网格。对任意固定 $c<1/36$，在充分大的 $N$ 上所有 $0\le e\le cN$ 都满足

$$
B(N,e)\ge f(\lfloor N/4\rfloor).
$$

由[无例外子族的增长常数](../erdos-733-degree-two/README.md)，对每个 $a<\pi/\sqrt3$ 最终还有 $B(N,e)>\exp(a\sqrt N)$。这是遗漏列表数量的下界。尚未证明它们占全部列表的比例，也没有确定全体列表的极限。

## 验收与复现

16 个任务首轮通过，17 个目标与独立题面一致。53 条声明的 63 条实际依赖与预检相符。Lean 4.30.0 内核、传递公理检查和 16 个项目模块重放通过。此案例未运行 Comparator 或空环境重放。

[Lean 成品](../../verified/erdos-733-sum/Solution.lean) · [回执](../../verified/erdos-733-sum/receipt.json) · [清单](../../verified/erdos-733-sum/manifest.json) · [依赖记录](../../verified/erdos-733-sum/dependencies.json)

从仓库根目录运行，选取新的运行目录。

```sh
P=examples/erdos-733-sum
R=.math-miner/erdos-733-sum-reproduction
A=verified/erdos-733-sum
python3 -m math_miner check-archive "$P" "$A" --require-manifest
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --order depth
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```
