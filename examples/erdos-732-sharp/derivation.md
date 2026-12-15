# Erdős #732 · 块相容列表计数的精确首项常数

[资料来源](references.md) · [依赖图](PROOF_GRAPH.md) · [独立题面](target-spec.lean)

记 F(n) 为 n 点上所有可实现的非增块大小列表数，log 为自然对数。用整数 s 满足 n≤s²。上界把重数拆成余数和商，再用整数分拆装下全部商。下界沿用 Alon 平面构造，素数定理用于让平面阶数任意接近 √n。

- **model**　任意两个不同点恰同属于一个块，每个块至少两点。把块大小按非增顺序列出，同样的列表只计一次。

## 固定的上游结果

- **meet**　任意两个不同块至多共用一个点。复用 MathMinerErdos732.overlap。
- **projective**　在 q²+q+1 点上按 Alon 构造得到组合数下界。复用 MathMinerErdos732.exact_lower_bound。
- **extend**　增加点并补二元块，列表数不减。复用 MathMinerErdos732.monotone_profiles。
- **partitions**　正整数 t 的分拆数小于 exp(π√(2t/3))。复用 PartitionGrowth.strict_upper。
- **theta**　Chebyshev 素数对数和 θ(x) 与 x 渐近等价。复用 chebyshev_asymptotic。
- **power**　平面构造的组合数下界至少为 q^(q−2)。复用 ErdosProblems.P732.binomial_lower_bound_pow。

## 关联计数与两种总量控制

- **degrees**　点度之和等于块大小之和。对关联矩阵交换求和次序。
- **moment**　任取 b 个不同的块，大小之和为 S，则点度平方和至多 S+b²。将平方展开为有序块对。对角线贡献 S，其他每对至多贡献 1。
- **square-mass**　所有块大小的平方和至多 2n²。互换点与块应用上式，利用每块至少两点，把一次项吸收到平方和。
- **remove-quadratic**　若 S²≤n(S+b²) 且 n≤s²，则 S≤bs+n。反设 S>bs+n，利用 S>bs 得到矛盾。
- **excess-mass**　所有大于 s 的块超出 s 的部分加起来至多 n。对这些块的点度用 Cauchy 不等式，再由二次不等式控制超额。

## 将重数拆成余数和商

- **weight**　按块大小重数加权求和等于对列表下标直接求和。按列表归纳，使用每个块大小不超过 n。
- **base-positive**　当 k≤s 时取基数 b(k)=⌊s²/k⌋+1，否则取 1。基数始终为正。只需要记录 k=1,…,s 的余数。
- **symbol-inj**　小块取标号 2k−1，大块取 2(k−s)，可唯一恢复 k。两段分别单调，且对正 k 两段奇偶性相反。
- **symbol-min**　合法块大小的标号都至少为 2。因此可以用 1 填充分拆。
- **quotient-cost**　每个大小的商乘标号再乘 n，至多为重数乘 2(k²+n·max(k−s,0))。小块用 b(k)k≥s²，大块用标号定义。
- **packet-weight**　每个大小的标号重复相应的商次，所得多重集总和等于商乘标号之和。按大小分组展开求和。
- **packet-count**　标号的重数恰好是相应的商。标号单射使其他项的贡献为零。
- **budget**　全部标号总和至多 6n。平方和贡献至多 4n，超额贡献至多 2n。
- **pad**　用 1 填满指定整数并转为分拆，所有至少为 2 的部件重数不变。过滤掉 0，补足所需的 1。
- **encoded**　列表总数至多为余数向量总数与 6n 的分拆数之积。从分拆读出商，由余数恢复所有重数，非增序再唯一确定列表。

## 有限规模上界

- **radix-count**　余数向量数乘 s! 不超过 (2s²)^s。对 1≤k≤s，逐项用 k·b(k)≤s²+k≤2s²。
- **radix-exp**　余数向量数至多为 (2s)^s exp(s)。利用 s^s/s!≤exp(s)。
- **explicit**　任意 n≥1 且 s²≥n 时，F(n) 至多为 exp(s log(2s)+s+π√(2/3)√(6n))。合并分拆与余数的两个计数上界。
- **round-bound**　若 1≤s≤x+1 且 x≥1，则 s log(2s)+s≤x(log x+2 log 4+3)。用 2s≤4x 及 log x≤x−1。
- **linear-upper**　对 n≥1，F(n)≤exp(√n(log n/2+2 log 4+3+2π))。取 s=⌈√n⌉，将取整和分拆造成的误差合并。

## 在任意充分大的规模上逼近下界

- **root-infty**　当 n 趋于无穷时 √n 趋于无穷。合成自然数嵌入和平方根的极限。
- **scale-prime**　任意 u>0，有 θ(ux)/x 趋于 u。对 θ 的渐近等价做换元。
- **short-interval**　若 0<a<b，则充分大 x 时 (ax,bx] 含素数。两端的 θ 值最终严格分离。若没有素数，两端求和项完全相同。
- **plane-scale**　任意固定 0<a<1，充分大 n 时存在素数 q，使 a√n+2≤q 且 q²+q+1≤n。选取 a 与 1 之间的两个固定比例，吸收平面点数和幂下界的常数损失。
- **from-prime**　只要能放下 q 阶平面，F(n) 至少为 q^(q−2)。用平面构造、二项式下界和扩点单调性。
- **linear-lower**　对每个 0<a<1，充分大 n 时 F(n)≥exp(√n((a/2)log n+a log a))。使用 q≥a√n 和 q−2≥a√n。
- **swallow**　任意正常数乘 log n 最终超过任意固定数。对数在无穷远发散。
- **below**　对每个 c<1/2，充分大 n 时 F(n)>exp(c√n log n)。选取 max(0,2c)<a<1。
- **above**　对每个 c>1/2，充分大 n 时 F(n)<exp(c√n log n)。用 (c−1/2)log n 吸收固定常数。
- **exact-constant**　log F(n)/(√n log n) 趋于 1/2。在 n>1 的尾区间上取对数，分别验证任意严格上下邻域。
