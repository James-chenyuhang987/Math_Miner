# Erdős #733 · 删去低例外点子族后仍保留归一化对数渐近

令 f(n) 为所有完整列表数，g(n) 为有零例外点实现的列表数，B(n,e) 计数任意实现都超过 e 个例外点的列表。K=2π/√3，C=π√(2/3)。详见[参考资料](references.md)。

- **model**　固定 d≥2，在 n 点中留 r=⌊n/d⌋ 个网格点，m=n−r 个点给无例外输入。把每条线的点数减 t 后的正部求和，记为 M(X,t)。先控制 M 小于 b=2m−r 的输入列表数，再把剩余输入与网格拼接。

## 复用已有的验收结果

- **part-log-limit**　log p(n)/√n→π√(2/3)。复用 partition-growth 中的 PartitionGrowth.log_limit。
- **part-one-le**　任意自然数至少有一个分拆。复用 partition-growth 中的 PartitionGrowth.one_le。
- **subset-lists**　该子族属于全部确定直线列表。复用 erdos-733-crossings 中的 Cross733.subset_lists。
- **sandwich**　每个 n 都有 1≤h(n)≤f(n)，且列表族有限。复用 erdos-733-crossings 中的 Cross733.sandwich。
- **incidence-core**　去掉二点线后的列表元素之和不超过 2n。复用 erdos-733-crossings 中的 Cross733.incidence_core。
- **core-inj**　给定 n 后，完整列表可从 M 唯一恢复。复用 erdos-733-profile 中的 Profile733.core_inj。
- **evaluate**　C√2=2π/√3。复用 erdos-733-degree-two 中的 Square733.evaluate。
- **difference-zero**　e(n)=o(n) 时，log f(n)/√n 与 max(K,log B(n,e(n))/√n) 的差趋于零。复用 erdos-733-grid 中的 Grid733.difference_zero。
- **transfer**　当 6t(⌊√r⌋+1)<r 时，将截断和至少 2n−r 的零例外列表注入 B(n+r,e)。复用 erdos-733-sum 中的 Join733.transfer。
- **g-scale**　若 s(n)→∞ 且 s(n)/n→q，则零例外列表在 s(n) 的对数除以 √n 趋于 (2π/√3)√q。复用 erdos-733-sum 中的 Join733.g_scale。
- **div-scale**　固定正整数 d 时，⌊n/d⌋与 n 的比值趋于 1/d。复用 erdos-733-sum 中的 Join733.div_scale。
- **core-sum**　t≥2 时核心保留了截断和 M。复用 erdos-733-sum 中的 Join733.core_sum。

## 短线按重数分组

- **bundle-count**　选任意固定正整数 j。对每种长度 i≤t+1，把重数除以 j 取整，得到多重集 U，其他长度不录入。
- **bundle-le**　取 j 份 U 合并，所得多重集包含于原核心。逐个长度用向下取整检查。
- **sum-le**　多重集包含推出元素和不增。补上差集，和只会增加。
- **bundle-sum**　若核心的总量至多 2m，则 U 的总量至多 ⌊2m/j⌋。比较 j 份 U 与原核心的总量。
- **bundle-lower**　核心中每项至少为 3 时，U 中每项至少为 2。正商要求原重数非零。
- **mod-recover**　对 i≤t+1，由 U 和记录的除法余数恢复原重数。余数小于 j，可放入 Fin(j+1)。

## 长线按长度平移

- **long-lower**　保留长度至少 t+2 的项并减 t，得到多重集 V。每项至少为 2。
- **long-sum**　t≥2 时，V 的总量不超过截断和。二点线不贡献，去掉长度 t+1 也不会增加总量。
- **long-back**　将 V 各项加 t，恢复全部长线。自然数减法在这个范围内没有截断。
- **recover-all**　V、U 和余数向量可以恢复任意核心。长线由 V 确定，其余重数由商和余数确定。
- **pack**　总量不超过 b 且各项至少为 2 的多重集可编码为 b 的分拆。补若干个 1，解码时全部去掉。
- **code-exists**　记 p 为分拆数，截断和小于 b 的无例外列表可保存为两份分拆和 t+2 个余数。长线占用的预算为 b，短线商占用的预算为 ⌊2m/j⌋。
- **light-upper**　截断和小于 b 的无例外列表数至多 L=p(b)p(⌊2m/j⌋)(j+1)^(t+2)。选择编码，解码核心后可由点对总数恢复完整列表。
- **light-split**　无例外列表数等于两类列表数之和。截断和至少 b 的列表恰好构成补集。
- **finite-sum**　若 e≤t²、t≥2 且 6t(⌊√r⌋+1)<r，则 g(m)≤L+B(m+r,e)，其中 b=2m−r。第二类输入用上一批的平移拼接单射。

## 尺度与预算

- **cutoff-bounds**　取 t=⌊√e⌋+2，则 t≥2 且 e≤t²。用整数平方根的上界。
- **cutoff-rate**　若 e(n)=o(n)，则 t/√n→0。分别控制平方根比值和常数偏移。
- **seed-fraction**　固定 d≥2 时 m/n→s=1−1/d。代入整除比值极限。
- **seed-large**　m 趋于无穷。m 至少是 n 的一半。
- **budget-fraction**　b/n→2s−1/d。先验证自然数减法不截断。
- **budget-large**　b 趋于无穷。因 m≥r 有 b≥m。
- **room-left**　固定 d 后，最终满足 6t(⌊√r⌋+1)<r。左侧除 n 后不超过 12t/√n，右侧除 n 后趋于 1/d。
- **combined**　对固定 d≥2 和 j≥1，最终有 g(m)≤L+B(n,e(n))。代入有限计数式，使用 m+r=n。

## 两份分拆的增长与间隔

- **partition-scale**　若整数序列 u→∞ 且 u/n→x，log p(u)/√n→C√x。先除以 √u，再乘 √(u/n)。
- **secondary**　log p(⌊2m/j⌋)/√n→C√(2s/j)。对 2m 应用整除比例极限。
- **cost-log**　L 为正，其对数为两份分拆数的对数与 (t+2)log(j+1) 之和。分拆数均至少为 1。
- **cost-limit**　固定 d、j 时，log L/√n→C√(2s−1/d)+C√(2s/j)。因 t/√n→0，余数向量不影响主项。
- **seed-limit**　d 趋于无穷时 K√s→K。用平方根连续性。
- **gap**　对每个固定 d≥2，C√(2s−1/d)<K√s。由 K=C√2 及 1/d>0。
- **pick-size**　对固定 d 可选固定 j 使 L 的归一化指数严格小于 K√s。增大 j 使第二项趋于零。

## 从数量比较到全体列表

- **twice-small**　若正计数的归一化对数极限有严格差，则较小计数的两倍最终仍小于另一个。log 2 除以平方根后趋于零。
- **half**　对任意固定 d≥2，最终 g(m)<2B(n,e(n))。选择合适的 j，使得 2L<g(m)，再代入有限和上界。
- **eventual**　对任意 a<K，最终 log B(n,e(n))/√n>a。先取固定 d 使 K√s>a，随后用 g(m)/2 下界。
- **abundance**　对任意 a<K，最终 B(n,e(n))>exp(a√n)。先验证 B 最终为正。
- **floor-difference**　令 u=log B(n,e(n))/√n，则 max(K,u)−u→0。低于 K 的部分最终小于任意给定正数。
- **same-rate**　全体列表与遗漏列表的归一化对数之差趋于零。用网格案例已证明的最大值比较，再移除常数 K。
- **limit-transfer**　两个归一化对数收敛到同一候选极限 L 互为充要条件。相加或相减趋于零的误差。
- **share-log**　遗漏列表所占比例的对数除以 √n 趋于零。两种计数最终为正，可以合并对数。
- **share-lower**　任意 a>0，遗漏比例最终大于 exp(−a√n)。对上一结论用指数函数。

## 统一到足够小的线性比例

- **extend-zero**　若 u 严格递增且 v(i)/u(i)→0，则把 v(i) 放在 u(i) 上，其他项补零，得到次线性序列。大下标在像集内对应的大下标也趋于无穷。
- **uniformize**　若对所有次线性例外上限最终成立，则存在某个固定 δ>0，对充分大的 n 和所有 e≤δn 统一成立。否则递增地选取违反结论的点数，保证 e/n≤1/(i+1)，再用补零序列得矛盾。
- **uniform-abundance**　每个 a<K 都存在 δ>0，使充分大的 n 和所有 e≤δn 有 B(n,e)>exp(a√n)。对指数下界用统一化引理。
- **uniform-share**　每个 a>0 都存在 δ>0，使充分大的 n 和所有 e≤δn 有 B(n,e)/f(n)>exp(−a√n)。将统一化引理用于比例下界。
