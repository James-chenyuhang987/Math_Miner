# Erdős #733 · 允许稀少例外点的列表增长常数

大直线至少包含三个配置点。例外点是落在三条或更多大直线上的配置点。令 H(n,e) 计数有某种实现只需至多 e 个例外点的完整列表，f(n) 计数全部列表。记 K=2π/√3，p(n) 为分拆数。详见[参考资料](references.md)。

- **model**　对列表选择一个实现和一个例外点集合 E。对于大直线，记 x 为线长，r 为线上的例外点数，s=x−r 为其余点数。正整数 d 在整次编码中固定。

## 复用已有的验收结果

- **rich-lines**　任意 k 富点直线族在 k²≤n 时满足 k³t≤2304n²，在 n≤k² 时满足 kt≤2304n。复用 erdos-733 中的 Miner733.rich_lines。
- **bucket-card**　每个兼容列表的第 i 桶重数不超过分段整数容量 cᵢ(2304,n)。复用 erdos-733 中的 Miner733.bucket_card。
- **profile-support**　若有逐桶容量，则兼容列表有限，列表总数至多为相应组合数乘积。复用 erdos-733 中的 Miner733.profile_support。
- **bucket-product**　任意桶数 b 的组合数乘积 ≤ exp(D(A)√n)，A≥1。复用 erdos-733 中的 Miner733.bucket_product。
- **nat-card-capped-dyadic-multisets-le**　所有受约束多重集的基数至多为 ∏ᵢ C(qᵢ+cᵢ,cᵢ)。复用 erdos-733 中的 Miner733.natCard_cappedDyadicMultisets_le。
- **encode-capped-dyadic-multiset-injective**　任意受容量约束的多重集可单射到定长桶编码。复用 erdos-733 中的 Miner733.encodeCappedDyadicMultiset_injective。
- **finite-both**　两种列表集合都有限，且 f(n)≤d(n)。复用 erdos-733-lower 中的 Lower733.finite_both。
- **core-inj**　给定 n 后，完整列表可从 M 唯一恢复。复用 erdos-733-profile 中的 Profile733.core_inj。
- **part-log-limit**　log p(n)/√n→π√(2/3)。复用 partition-growth 中的 PartitionGrowth.log_limit。
- **part-one-le**　任意自然数至少有一个分拆。复用 partition-growth 中的 PartitionGrowth.one_le。
- **sandwich**　每个 n 都有 1≤h(n)≤f(n)，且列表族有限。复用 erdos-733-crossings 中的 Cross733.sandwich。
- **evaluate**　C√2=2π/√3。复用 erdos-733-degree-two 中的 Square733.evaluate。
- **value**　受限列表的归一化对数极限为 2π/√3。复用 erdos-733-degree-two 中的 Square733.value。

## 基本范围和实际例外点

- **cover**　无例外点的子族包含于允许 e 个例外点的族，后者包含于全部列表。分别取空集和忘掉例外点集合。
- **zero-family**　H(n,0) 计数的列表族恰是第 31 批的受限列表族。基数为零的有限集是空集。
- **full-family**　允许 n 个例外点时得到全体列表。取整个配置为例外集。
- **compare-counts**　三个列表族均有限，且 1≤H(n,0)≤H(n,e)≤f(n)。全体有限，最小子族非空。
- **bad-set**　允许的例外集合可以直接取为落在至少三条大直线上的配置点。这些点须属于任意可行的 E，它们自己组成的集合又满足所有要求。

## 第一类直线用分拆编码

- **cut-count**　每条直线有 x=s+r。用 E 与其补集分割线上点。
- **not-cheap**　若 d(x−1)>(d+1)s，则 r≥2 且 x≤(d+1)r。若 r≤1 就有 x−1≤s。另由严格不等式得到 (d+1)s<dx。
- **regular-sum**　任意一组大直线的非例外点数之和至多 2n。按点换序求和，每个非例外点至多被计算两次。
- **divide-room**　dt≤(d+1)2n 时 t≤R=2n+⌊2n/d⌋。自然数中分离 2n，处理向下取整。
- **charge**　第一类大直线满足 d(x−1)≤(d+1)s，其 x−1 之和至多 R。逐线求和并应用非例外点的关联数上界。
- **save-partition**　第一类线长可用 R 的一份整数分拆无损保存。所有 x−1 至少为 2，用 1 补齐。删去 1 后将每项加一。

## 其余直线在例外点集上计数

- **scale-le**　若 q≤(d+1)k，则 k 的两段式关联界给出 q 的两段式界，系数 A=2304(d+1)³。分别放大三次项和一次项。
- **cap-alternative**　若 q³m≤Ae² 或 qm≤Ae，就有 m 不超过对应二进桶容量。比较 q² 与 e，将任一成立的界转换为对应区间的界。
- **scaled-rich**　一组 m 条直线每条经过至少两个例外点且 q≤(d+1)r 时，q³m≤Ae² 或 qm≤Ae。非空时取最小 r 作为富点阈值 k，把 Szemerédi–Trotter 界用于 E。空集直接成立。
- **expensive-cap**　第二类大直线在每个二进桶中的条数都不超过用 e 计算的容量。桶下端为 q。对桶内原始大小 x 有 q≤x≤(d+1)r。
- **save-bins**　第二类大直线的原始大小多重集属于带容量限制的二进桶空间。支持范围由 n 决定，容量由 e 决定。

## 组合与解码

- **cut-core**　去掉全部 2 后的大小多重集，等于两类大直线大小多重集之和。在映射到线长之前按直线分类，因此保留了每个长度的重数。
- **package**　每个列表有一对编码，能恢复去掉 2 后的多重集。选择一种实现，用分拆保存第一类，用二进桶保存第二类。
- **card-codes**　H(n,e) 至多为两种编码空间的基数之积。用点对数恢复 2 的重数，推出所选编码为单射。
- **bin-size**　第二类的编码空间大小至多 exp(D(A)√e)。直接用已有的二进桶乘积估计，即使 n 与 e 不同也成立。
- **finite-bound**　对任意 d≥1，H(n,e)≤p(R) exp(D(A)√e)。相乘并转为实数。

## 先固定 d 再取极限

- **room-upper**　R≤(2+2/d)n。去掉向下取整。
- **money-bound**　正点数时，log p(R)/√n 不超过 log p(R)/√R 乘 √(2+2/d)。分子非负，使用 R 的线性上界。
- **edge-tendsto**　K(d)=π√(2/3)√(2+2/d) 随 d 增大趋于 K。用平方根连续性和第 31 批的常数化简。
- **money-eventually**　固定 d 后，log p(R)/√n 最终小于任意严格大于 K(d) 的数。R≥n 趋于无穷，用分拆渐近式。
- **rate-bound**　log H(n,e)/√n ≤ log p(R)/√n + D(A)√(e/n)。检查对数正参数，再用乘积与平方根商公式。
- **small-error**　固定 D 后，D√t 在 t≥0 充分小时小于任意正容差。在零点使用连续性。
- **uniform-upper**　对任意 a>K，存在 δ>0，使充分大的 n 和所有 e<δn 都有 log H(n,e)/√n<a。先取固定 d 使 K(d)<a，给分拆项留一半余量，再取足够小的 δ 控制第二项。
- **sparse-limit**　若 e(n)/n→0 则 log H(n,e(n))/√n→K。用零例外子族给出下界，统一上界给出上极限。
- **fixed-limit**　例外点数量上限固定时常数也为 K。固定自然数除以 n 趋于零。
- **sqrt-fraction**　⌊√n⌋/n→0。在正整数上用 1/√n 夹逼。
- **sqrt-limit**　允许 ⌊√n⌋ 个例外点时常数仍为 K。将平方根上限代入一般结论。
- **criterion**　若存在 e(n)=o(n) 使充分大时每个列表都有满足该上限的实现，则全体归一化对数也趋于 K。此时两族最终相等，假设本身没有证明。

## 全体列表偏离常数的等价条件

- **floor-upper**　可取 δ>0 使 e=⌊δn⌋ 的上界最终严格小于给定的 a>K。将统一上界中的 δ 减半以满足严格不等号。
- **proportion**　若受限族的归一化对数小于 a，而全部的至少为 b，则二者比例小于 exp(−(b−a)√n)。在 n>0 时两项均可取对数。
- **concentration**　给定 b>K，存在 δ,c>0，使充分大且全体归一化对数至少为 b 的 n 上，H(n,⌊δn⌋)/f(n)<exp(−c√n)。取 K<a<b，令 c=b−a。
- **often-large**　若全体归一化对数不趋于 K，则某个 b>K 被无穷多次达到或超过。下界由无例外子族保证，反设可得收敛。
- **dichotomy**　全体归一化对数趋于 K，或存在固定 δ,c>0 使上述比例界无穷多次成立。在达到 b 的无穷多个点数上应用比例估计。
- **uniform-lower**　若全体归一化对数趋于 K，则对每个 c>0，最终对一切 e 有 H(n,e)/f(n)>exp(−c√n)。零例外子族与全体归一化对数之差趋于零，比例对所有 e 有同一下界。
- **alternative-iff**　不趋于 K 当且仅当某个固定线性例外上限下的比例在无穷多点数上以严格正的归一化指数衰减。合并两个方向。此等价式没有判定哪一侧成立。
