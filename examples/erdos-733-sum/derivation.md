# Erdős #733 · 平移拼接与需要大量例外点的列表数

在 n 点确定的完整列表中，将长度至少三的项组成的多重集记为核心。B(n,e) 计数每一种实现都需要超过 e 个例外点的列表。例外点属于至少三条长度至少三的直线。详见[参考资料](references.md)。

- **model**　给两个配置中的一个做平移，使两者不相交，并且双方的任何确定线都不经过对方的点。在这样的配置上，大直线的多重集相加。对整数 t≥2，用 M(X,t) 表示所有线长减 t 后的正部之和。

## 复用已有的验收结果

- **all-rich-lines**　所有 k 富点直线构成有限集且满足上述两段界，k≥2。复用 erdos-733 中的 Miner733.all_rich_lines。
- **finite-both**　两种列表集合都有限，且 f(n)≤d(n)。复用 erdos-733-lower 中的 Lower733.finite_both。
- **meet-finite**　两条不同直线的交集至多一个点。复用 erdos-733-lower 中的 Lower733.meet_finite。
- **recover**　将完整列表中过滤出至少 3 的项，恰好恢复多重集。复用 erdos-733-lower 中的 Lower733.recover。
- **graph-fiber**　任一水平集 y−ax=b 是一条无限直线。复用 erdos-733-crossings 中的 Cross733.graph_fiber。
- **separating**　线性函数 y−ax 可在旧点上取互异值。复用 erdos-733-crossings 中的 Cross733.separating。
- **subset-lists**　该子族属于全部确定直线列表。复用 erdos-733-crossings 中的 Cross733.subset_lists。
- **sandwich**　每个 n 都有 1≤h(n)≤f(n)，且列表族有限。复用 erdos-733-crossings 中的 Cross733.sandwich。
- **core-inj**　给定 n 后，完整列表可从 M 唯一恢复。复用 erdos-733-profile 中的 Profile733.core_inj。
- **split-core**　每个完整列表的多重集是 M 加上全部 2。复用 erdos-733-profile 中的 Profile733.split_core。
- **pair-total**　完整列表满足 W(X)=n(n−1)。复用 erdos-733-profile 中的 Profile733.pair_total。
- **value**　受限列表的归一化对数极限为 2π/√3。复用 erdos-733-degree-two 中的 Square733.value。
- **place**　n≤k² 时，可在网格上选 n 个点。复用 erdos-733-grid 中的 Grid733.place。
- **mass-upper**　若 t≥2，e≤t²，且 X 有至多 e 个例外点的实现，则 M(X,t)≤2n。复用 erdos-733-grid 中的 Grid733.mass_upper。
- **grid-mass**　若 t≥2，则网格子集的完整列表满足 4n≤M(X,t)+6kt。复用 erdos-733-grid 中的 Grid733.grid_mass。
- **threshold-bounds**　当 n≥49，取 k=⌊√n⌋+1 和 T=⌊(⌊√n⌋−1)/3⌋，有 T≥2、3kT<n。复用 erdos-733-grid 中的 Grid733.threshold_bounds。
- **threshold-scale**　T/√n→1/3。复用 erdos-733-grid 中的 Grid733.threshold_scale。

## 平移与避开已有直线

- **shift-mem**　同时平移点和直线保持关联。用仿射平移的像及加法消去。
- **undo**　平移后的直线包含某点当且仅当反向平移的点在原线上。对点加负平移向量。
- **inverse**　先正向再反向平移恢复原直线。用逐点归属判定仿射子空间相等。
- **shift-inj**　固定向量的直线平移为单射。反向平移为左逆。
- **shift-count**　同时平移点集和直线保持线上点数。过滤平移后的像，利用点平移的单射性。
- **unshift-count**　只平移点集与反向平移被测直线所得计数相同。对反向平移的直线用上一结果。
- **move**　经过平移后大直线的大小多重集保持不变。把原有直线族通过单射变换到新位置，并用逆向平移排除其他直线。
- **path-inj**　平移向量 v(u)=(u,au) 关于参数为单射。比较第一坐标。
- **path-neg**　v(−u)=−v(u)。比较两个实坐标。
- **fiber-small**　选择使 y−ax 在已有点集上为单射的 a。任意给定点沿 v(u) 移动时只在有限多个参数碰到一条原有确定线，因轨迹与确定线不同。
- **finite-forbidden**　全部会使第二组点碰到第一组已有确定线的参数构成有限集。对有限多个点和有限多条线取并。
- **free**　若参数不在禁用集合，则第二组平移后在第一组的确定线上有零个点。直接用排除条件。
- **translate-apart**　任意两组有限点可通过平移一组使两组分离。选一个同时区分两组点的斜率，排除正向、反向的坏参数，以及点重合的参数。

## 拼接列表与消去

- **union-count**　对不交点集，任意直线上的点数相加。过滤与不交并相容。
- **combine**　两个分离配置拼接后，大直线大小的多重集直接相加。一条至少含三点的线必有两点来自同一组，不能再经过另一组的点。
- **core-realized**　每个完整列表有一组点准确实现它的核心。在所有确定线中筛出至少三点的线。
- **adjoin**　对 n 点和 m 点的任意两个完整列表，存在 n+m 点的列表，其核心是给定核心之和。先平移再拼接，最后取全部确定直线。
- **unique**　指定两个输入列表和总点数时，拼接列表唯一。由点对公式恢复长度为 2 的项。
- **cancel**　固定第二个输入及两组点数，拼接列表可恢复第一个输入。消去第二个核心后用第一组点数恢复。
- **weigh**　有序异点对总数的增量为 2nm。按第一组内部、第二组内部和跨组分类。
- **twos**　有序点对总数等于核心中各项 x(x−1) 的和再加二点线数的两倍。从点对恒等式拆出长度为 2 的项。
- **ordinary-count**　拼接额外产生 nm 条二点线。核心的点对贡献相加，比较三份计数。
- **complete**　完整输出的多重集为两个输入之和再加 nm 个 2。分别比较两部分。
- **core-sum**　t≥2 时核心保留了截断和 M。二点线贡献为零。
- **mass-add**　拼接的截断和等于两个输入的截断和之和。对核心分配求和。

## 从网格反例到列表数量

- **large-profile**　r≤k² 时存在 r 点列表，截断和至少为 4r−6kt。取网格中的 r 个点。
- **inject-grid**　若 n 点列表族每份截断和至少为 b，且 2(n+r)+6kt<b+4r，则其数目不超过 B(n+r,e)，其中 e≤t²。与固定网格拼接，截断和会超过 2(n+r)，且可消去网格恢复输入。
- **boost**　上一单射适用于没有例外点的列表中截断和至少 b 的子族。直接限制定义域。
- **transfer**　当 6t(⌊√r⌋+1)<r 时，将截断和至少 2n−r 的零例外列表注入 B(n+r,e)。取 k=⌊√r⌋+1。
- **every-list**　若网格的截断和本身就超过 2(n+r)，则允许使用全部 n 点列表。取 b=0。
- **quarter**　当 6t(⌊√N⌋+1)<N 时，B(N,e)≥f(⌊N/4⌋)，其中 t≥2 且 e≤t²。余下至少四分之三的点分给网格。
- **quarter-eventually**　每个 c<1/36 对所有充分大的 N 与所有 e≤cN 都有上述下界。把上一案例的网格阈值除二取整，证明平方与 N 的比值趋于 1/36。

## 归一化指数

- **div-scale**　固定正整数 d 时，⌊n/d⌋与 n 的比值趋于 1/d。用上下相差 1/n 的夹逼。
- **g-scale**　若 s(n)→∞ 且 s(n)/n→q，则零例外列表在 s(n) 的对数除以 √n 趋于 (2π/√3)√q。复用精确增长常数，调整归一化。
- **quarter-rate**　取 s(n)=⌊n/4⌋ 时，得到 π/√3。用除法的比例极限。
- **abundant**　对 c<1/36 和 a<π/√3，充分大时所有 e≤cn 均有 B(n,e)>exp(a√n)。先把四分之一规模的全体列表注入，再取其中的零例外子族。
