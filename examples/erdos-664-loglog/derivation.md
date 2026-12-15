# Erdős #664 · 完整设计的对数除以二重对数下界

[资料来源](references.md) · [依赖图](PROOF_GRAPH.md) · [独立题面](target-spec.lean)

记 s≥2，k≥2^(8s)，取素数 k^(24k)≤q≤2k^(24k)，m=q²+q+1。平面有 m 个点和 m 条直线。每点复制 2s 个标签，均匀选取全部标签点的一个子集 X，令 R 为其点投影。

- **model**　所有块都取同一批保留点 R 与射影直线的交集。希望每线遗漏比例小于 1/s，且 R 内每个击中集与某条线相交超过 k 个点。

## 复用已归档的几何、概率与计数

- **pg-size**　素数阶平面的点数为 q²+q+1。复用 Design664.use_card_PG。
- **belongs**　将点集成员关系转为点线关联。复用 Design664.use_mem_linePts。
- **join-line**　不同两点有唯一公共直线。复用 Design664.use_existsUnique_line。
- **line-size**　每条直线恰含 q+1 个点。复用 Design664.use_linePts_card。
- **sum-lines**　点集 C 的点线关联总数是 (q+1)|C|。复用 Design664.use_sum_linePts_inter_card。
- **line-fail**　第一类坏样本，即至少一条线遗漏过多点，少于全部样本的一半。复用 Design664.line_error。
- **lift-hit**　点投影与 S 相交则带标签样本与 S 的所有标签点组成的集合相交。复用 Design664.proj_meets。
- **preserve**　每线保留下来的点超过原来的 (s−1)/s。复用 Design664.dense_line。
- **total-size**　对全部直线双计数，保留点数 n 满足 (s−1)m<sn。复用 Design664.dense_total。
- **from-density**　用 n≤m<(q+1)² 把块大小下界改写为根号形式。复用 Design664.size_sqrt。
- **relabel**　将公共点集及各块重编号，点对覆盖和击中性质保持。复用 Design664.induced。
- **adjust**　按给定的 c<1 和下界 N 选取 s≥max(2,N)，使 1−1/s>c。复用 Design664.choose_k。
- **estimate**　每个事件的依赖邻居数和两两交集大小受控时，同时击中的比例有指数上界。复用 CubeHit.degree_bound。
- **iterate-boxes**　在点线系统中迭代缩小容器并控制数量。复用 LineBox.cascade。

## 容器数的对数上界

- **start**　给定 s 与 k 的关系可推出 k≥256 且 k≥s。用 s≤2^s。
- **order-large**　q≥k^8，q≥k 且 q≥6。直接比较 k 的幂次。
- **z-range**　取 r=k+1 和 z=k^20，则 8r²≤z，且 2rz^r≤q。把左边分别控制在 k³ 和 k^(2+20(k+1)) 以内。
- **plane-range**　平面点数 m 满足 m+1≤k^(50k)。用 q 的上界及 4≤k。
- **plane-steps**　m+1≤2^(k³)。利用 k≤2^k，所以容器缩小 k³ 轮足够。
- **plane-log**　log(m+1)≤50k log k，且 log(m+1)≤k³。在两个上界中各取一次自然对数。
- **memory-cap**　单步指纹长度 w=⌊64r³q/z⌋ 至多为 512 k³q/k^20。用 r≤2k。
- **log-count**　取 M=(m+1)^(wk³)，有 log M≤q/k^8。将指纹上界、层数及 log(m+1) 相乘，再用 k³≥512。
- **enough**　有 q/k^8+1≤q/(4k⁴)。由 q≥k^8 和 k⁴≥8。
- **errors**　有 2M exp(−q/(4k⁴))<1。指数衰减抵消容器数后还剩至少 1 的指数余量。

## 平面上的全部轻线

- **straight**　不同两线至多相交一点。否则同一对点落在两条不同直线上。
- **through**　每一点恰有 q+1 条直线通过。对单点集求点线关联总数。
- **small-family**　至多 M 个大小至多 16kq 的容器足以覆盖每线至多含 k 个点的集合。验证平面上的点线条件，再应用 k³ 轮的收缩。
- **light-many**　把与 C 相交至多 64k 个点的直线组成 J，若 |C|≤16kq，则 2|J|≥q²。其余每条直线的关联数大于 64k，关联总量为 (q+1)|C|。
- **tag-size**　每条轻线的标签集合至多有 64k·2s 个元素。标签集合取该线与 C 的交集乘上全部 2s 个标签。
- **tag-pair**　两条不同线的标签集合交集至多有 2s 个元素。至多一个公共点。
- **tag-neighbors**　每条轻线的标签集合最多与 64k(q+1) 个其他轻线的标签集合相交。经过每个公共点的直线只有 q+1 条，取并集上界。
- **rate-size**　令 p=1/(qk⁴)，则 p·2^(64k·2s)≤1。由 2^(8s)≤k，把二次幂控制在 k^(16k) 以内。
- **rate-degree**　有 64k(q+1)p·2^(2s)≤1/2。利用 2^(2s)≤k 及 q+1≤2q。

## 排除第二类坏样本

- **mem-hits**　若样本与下标族中每个集合都相交，则属于命中事件。写出有限集筛选条件。
- **bad-sub**　若 C 与 R 的交集击中所有线，则样本击中全部轻线的标签集合。把投影中的公共点提升到一个被选中的标签点。
- **hit-small**　固定容器 C 时，这类样本的比例至多为 exp(−q/(4k⁴))。应用局部相关概率界及轻线数量下界。
- **family-error**　对全部容器取并集后，第二类坏样本少于全部样本的一半。逐项求和并代入容器数和指数界的比较。
- **select**　可选出同时保留足够多点、且没有低交数击中集的公共点集 R。避开两类坏事件。若存在低交数击中集，它会包含在某个容器内，与选择的样本矛盾。
- **build**　给定范围内每个素数 q 都产生所需完整设计。对 R 重编号，保留点对唯一覆盖，将每线的密度换算为 (1−1/s)√n 的块下界。

## 消去 q，比较原命题与加强版

- **dimensions**　有 q<n≤m<2n，其中 n≤m 由点集限制给出。由 s≥2 和 (s−1)m<sn 得 m<2n，再用 m=q²+q+1。
- **log-interval**　有 0<log log n，log n/(50 log log n)≤k，且 log log n≤3 log k。由 q<n 得 log n≥k，另外用 log(m+1) 的两个上界。
- **index-limit**　取 k=2^(8s) 时有 3 log k≤17s。用 log 2≤17/24。
- **witness**　每个 s≥2 都有 n>s 的设计，所有击中集与某块相交超过 s 和 log n/(50 log log n)。用 Bertrand 定理在 k^(24k) 与其两倍之间选择素数。
- **coefficients**　(1−1/s)m<n 且 1−17/(log log n)≤1−1/s。在正分母上交叉相乘。
- **near-full**　对任意 c<1 和 N，可让 n>N，取 b=max(c,1−17/(log log n))，同时有 bm<n、每个块大小超过 b√n，且保留交数下界。先取 s 使 1−1/s>c，再利用同一设计的密度与对数估计。
- **fixed**　任意固定 c<1 都有任意大规模满足严格的 log n/(50 log log n) 交数下界。将上面的块系数放宽到 c。
- **nie**　Nie 定理 1.2 的完整设计存在。取 c=0.6，用 log log n>0 将分母中的 50 放宽到 100，并使用原文的非严格下界。
