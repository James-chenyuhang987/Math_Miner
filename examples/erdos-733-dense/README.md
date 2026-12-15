# Erdős #733 · 删去低例外点子族后的对数渐近

[推导](derivation.md) · [依赖图](PROOF_GRAPH.md) · [独立题面](target-spec.lean) · [边界例子](statement-check.lean) · [文献与许可](references.md)

给定 $n$ 个不同的平面点，把每条至少过两个点的直线所含的点数从小到大排列。记这样得到的不同列表数为 $f(n)$。至少过三个点的线称为大直线。落在三条或更多大直线上的配置点称为例外点。

同一列表可有多种几何实现。删去**至少有一种实现**只需要至多 $e$ 个例外点的列表，剩余列表在**每个实现**里都需要超过 $e$ 个例外点。用 $B(n,e)$ 表示剩余列表数。

## 剩下多少列表

对任意非负整数序列 $e(n)=o(n)$，

$$
\frac{\log f(n)-\log B(n,e(n))}{\sqrt n}\longrightarrow 0.
$$

所以对每个实数 $L$，全体列表的归一化对数收敛到 $L$，当且仅当剩余列表的归一化对数也收敛到 $L$。特别地，即使删去所有能以至多 $\lfloor\sqrt n\rfloor$ 个例外点实现的列表，研究这个极限仍与原问题等价。

还有两条对小线性阈值统一成立的估计。记 $K=2\pi/\sqrt3$。

- 对每个 $a<K$，存在 $\delta>0$，使充分大的 $n$ 和所有 $0\le e\le\delta n$ 都有 $B(n,e)>\exp(a\sqrt n)$。
- 对每个 $\varepsilon>0$，存在 $\delta>0$，使充分大的 $n$ 和所有 $0\le e\le\delta n$ 都有 $B(n,e)/f(n)>\exp(-\varepsilon\sqrt n)$。

这里 $\delta$ 可随所选精度变化。上述结论不能推出 $B/f\to1$，也没有确定全体列表的极限是否存在或是否等于 $K$。

## 为什么只留很少的网格点就够了

1. 固定整数 $d\ge2$，留 $r=\lfloor n/d\rfloor$ 个点做[四方向网格](../erdos-733-grid/README.md)。其余 $m=n-r$ 个点从[无例外点子族](../erdos-733-degree-two/README.md)中选取输入列表。记这个子族的计数为 $g(m)$。取 $t=\lfloor\sqrt{e(n)}\rfloor+2$，以 $M(X,t)=\sum_{x\in X}\max(x-t,0)$ 是否小于 $b=2m-r$ 为界分成两类。
2. 若 $M<b$，去掉二点线。长度至少 $t+2$ 的项各减去 $t$，用一个分拆记录。将其余各长度的重数分别除以固定正整数 $j$，用另一分拆记录商，再记录余数。两份分拆都能用 1 补足预算，解码时去掉 1 即可。给定点数后，二点线的重数由点对数唯一确定。这一类至多有

   $$
   L=p(b)\,p(\lfloor 2m/j\rfloor)(j+1)^{t+2}
   $$

   种，其中 $p$ 是整数分拆数。若 $M\ge b$，则通过[平移拼接](../erdos-733-sum/README.md)把该类单射到剩余列表中。所需的 $6t(\lfloor\sqrt r\rfloor+1)<r$ 对固定 $d$ 最终成立。
3. 于是 $g(m)\le L+B(n,e(n))$。令 $s=1-1/d$ 和 $C=\pi\sqrt{2/3}$。[分拆渐近](../partition-growth/README.md)给出 $\log L/\sqrt n$ 的极限为 $C\sqrt{2s-1/d}+C\sqrt{2s/j}$。第一项严格小于 $K\sqrt{s}$，选足够大的固定 $j$ 就能使两项之和依然严格小于 $\log g(m)/\sqrt n$ 的极限。因此最终有 $B(n,e(n))>g(m)/2$。
4. 让 $d$ 足够大，可使 $K\sqrt{s}$ 超过任意给定的 $a<K$。再用[网格案例中的计数比较](../erdos-733-grid/README.md)去掉最大值中的常数项，得到对数差极限。若某条统一估计失败，可依次取越来越大的反例 $n_i$，使 $e_i/n_i\le1/(i+1)$，其余位置补零，即与次线性序列的结论矛盾。

## 验收与复现

22 个任务首轮通过，15 个目标与独立题面一致，另有 8 个例子。55 条声明、80 条直接依赖与预检完全一致。准备阶段复用了 12 个支持模块的构建，Lean 4.30.0 内核、传递公理检查和 17 个项目模块的 leanchecker 重放通过。首次导出时未运行空环境导入重放。另在干净副本中以计划顺序重放全部任务，成品、回执和实际依赖逐字节一致，[空环境导入重放](../../docs/replay-imports.md)也已通过。未运行 Comparator。

[Lean 成品](../../verified/erdos-733-dense/Solution.lean) · [回执](../../verified/erdos-733-dense/receipt.json) · [清单](../../verified/erdos-733-dense/manifest.json) · [依赖记录](../../verified/erdos-733-dense/dependencies.json)

从仓库根目录运行，选取新的运行目录。

```sh
P=examples/erdos-733-dense
R=.math-miner/erdos-733-dense-reproduction
A=verified/erdos-733-dense
python3 -m math_miner check-archive "$P" "$A" --require-manifest
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --order depth
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```
