# Erdős #664 · 完整设计的任意固定系数反例与显式立方根下界

[来源及证明范围](references.md) · [Nie 原文路线](paper/notes.md) · [本地依赖图](PROOF_GRAPH.md)

记 m=q²+q+1，k≥2。取 U 为射影平面的点集与 2k 个标签的笛卡尔积。样本 X 遍历 U 的所有子集，R 是 X 的点投影。log 表示自然对数。

- **model**　把所有直线都限制到同一 R 上，保留点对的唯一覆盖。对每条线 S 要求 k|S∖R|<|S|，同时排除交每条线都在 1 到 k 点之间的击中集。

## 上游射影平面和加权容器

- **card-pg**　素数阶射影平面恰有 m 个点。调用 Mira Leung 的 Proof.lean 第 72 行 card_PG，取自固定提交。
- **mem-linepts**　将属于直线点集改写为点线关联。调用 Mira Leung 的 Proof.lean 第 107 行 mem_linePts，取自固定提交。
- **existsunique-line**　任意两个不同点有唯一公共直线。调用 Mira Leung 的 Proof.lean 第 225 行 existsUnique_line，取自固定提交。
- **linepts-card**　每条直线恰含 q+1 个点。调用 Mira Leung 的 Proof.lean 第 253 行 linePts_card，取自固定提交。
- **sum-linepts-inter-card**　任给点集 R，各线交点数之和为 (q+1)|R|。调用 Mira Leung 的 Proof.lean 第 449 行 sum_linePts_inter_card，取自固定提交。
- **containerbeta-nonneg**　上游容器参数 β 非负。调用 Mira Leung 的 Proof.lean 第 1600 行 containerBeta_nonneg，取自固定提交。
- **iterated-containers**　每线至多含 k 个点的集合包含在某个大小至多 6kq 的容器中，容器数至多为 (m+1)^(LE)。调用 Mira Leung 的 Proof.lean 第 2516 行 iterated_containers，取自固定提交。
- **card-powerset-hit-disjoint**　两两不交的点集在公平样本下被全部击中的比例等于各自击中比例之积。调用 Mira Leung 的 Proof.lean 第 2716 行 card_powerset_hit_disjoint，取自固定提交。
- **exists-disjoint-light-lines**　每个小容器 C 可选 ⌊q/(50k)⌋ 条线，各自与 C 的交集至多 12k 个点，且这些交集两两不交。调用 Mira Leung 的 Proof.lean 第 2872 行 exists_disjoint_light_lines，取自固定提交。

## 第一类坏样本，某条线遗漏过多点

- **miss-sub**　若 S 上至少遗漏 |S|/k 个点，样本避开 T 的全部标签，其中 T 是遗漏点集。将 T 放入所有可选子集的并集界。
- **miss-count**　对任何有限集 S，坏样本数乘以 2^|S| 不超过总样本数。固定 T 消去至少 2|S| 个自由位，T 的选择至多 2^|S| 种。零轮和空集分别检查。
- **plane-exp**　q≥6 时 m<2^q。在 6 处验证，此后二次式的增长倍数小于 2。
- **line-error**　全平面第一类坏样本的比例严格小于一半。对 m 条线各套用 2^(−q−1) 的比例上界。

## 第二类坏样本，某个容器足以击中全部直线

- **proj-meets**　若投影碰到 S，则样本碰到 S 与标签集的积。从像的成员取原像。
- **lift-disjoint**　不交性在乘上同一个标签集后保持。对所有不同下标应用乘积不交判据。
- **escape-le**　记 p=2^(−24k²)，则 0<p≤1。这是单个小交集完全未被选中的概率下界。
- **samples-hit**　给定 |C|≤6kq，使 C∩R 击中全部直线的样本比例至多为 (1−p)^⌊q/(50k)⌋。每个不交的轻线交集至多有 12k·2k 个标签点，使用有限乘积公式。
- **bad-union**　若容器数上界乘以单个容器的概率界小于 1/2，则第二类坏样本的比例小于一半。对所有容器使用并集界，不要求不同容器之间独立。

## 让递归常数对变化的 k 仍然有效

- **cap-lower**　定义 D(r,C)=2^(4r²)C，则 r≥2 且 C≥1 时 D≥8rC。由 r≤2^r 控制一次因子。
- **cap-step**　从 r+1 降到 r 时，把递归更新的 C 代入 D 后，至多得到旧值的一半。C 的倍增因子为 2(2^(r+3)(r+1)+1)，比较 2 的幂。
- **cap-control**　四个容器参数满足 α≥1/D，β≤D，最小 τN≤D，最大 τ≥1/D²。以 r=2 为基，按递归定义同时归纳四条估计。
- **scale-large**　记 W=2^(32k²)，则 W≥100k。将 100k 控制在 2^(7+k) 之内。
- **scale-pos**　W≥100。使用 k≥2。
- **control-scaled**　容器定理取 r=k+1、C=2 时，四条界都可以用 W 代替 D。估计 4(k+1)²+1≤32k²。
- **order-large**　若 q≥2^(4096k³)，则 q≥6 且 q≥100k。比较 q 的下界与 W。
- **root-power**　记 z=q^(1/(4k))，则 z^(4k)=q 且 z⁴=q^(1/k)。使用实数幂的乘法公式。
- **root-lower**　给定的 q 保证 z≥W³²。两边取 4k 次幂后比较指数。
- **root-order**　有 1≤W≤z 且 z⁵≤q。利用 k≥2。
- **container-ready**　取 Q=6kq/z⁴，最小 τN 不超过 Q，1/z⁴ 不超过最大 τ。分别用 W≤z≤q/z⁴ 和 W²≤z⁴。

## 容器总数对比避开轻线的概率

- **log-order**　log(q+1)≤8kz，log(m+1)≤12kz。以 q² 和 q³ 界住两个对数的自变量，再用 log q=4k log z。
- **steps-bound**　L=⌈2 log(q+1)/α⌉≤W³z。用 α≥1/W 和 k≤W 吸收向上取整。
- **digits-bound**　E=⌊βQ⌋ 满足 Ez⁴≤W³q。用 β≤W 及 6k≤W。
- **cost-log**　令 M=(m+1)^(LE)，有 (log M)z⁴≤W⁷z²q。对两个次数和底数的对数分别估计。
- **cost-small**　有 (log M)W⁴≤q。由 z≥W³² 得 W¹¹≤z²。
- **light-floor**　t=⌊q/(50k)⌋ 满足 q≤tW。q≥100k 足以吸收整除余数。
- **light-cost**　有 q≤tpW²。用 pW≥1。
- **error-log**　有 log M−tp≤−1。W≥100 且 q≥4W⁴，故 t 次试验的衰减超过容器数的代价。
- **error-small**　有 M(1−p)^t<1/2。使用 1−p≤exp(−p) 与 exp(−1)<1/2。

## 构造与重编号

- **chosen-points**　存在公共点集 R，每条线只遗漏小于 1/k 的比例，且任意击中全部线的子集都与某条线相交超过 k 个点。两类坏样本合计少于全部。若有反例击中集，它必包含在某个小容器中，导致第二类坏事件。
- **dense-line**　每个合格的 S 满足 (k−1)|S|<k|R∩S|。分开交集与差集。
- **dense-total**　合格 R 满足 (k−1)m<k|R|。双计数所有保留的点线关联，约去 q+1。
- **size-sqrt**　n≤m 时，(k−1)(q+1)<kx 推出 (1−1/k)√n<x。利用 n<(q+1)²。
- **induced**　将 R 与全部直线重编号后，每对点仍恰在一块，击中集的强制交数及各块基数均保持。交集的像等于像与对应直线的交，单射保留基数。
- **prime-design**　每个素数 q≥2^(4096k³) 都给出所需完整设计，块大小超过 (1−1/k)√n。取 n=|R|，m=q²+q+1。

## 消去素数阶，得到题面的量词

- **n-lower**　有 m<2n 且 k<n。由 2(k−1)≥k 及 q≥100k。
- **log-plane**　若 q≤2·2^(4096k³)，则 log m<10000k³。用 m≤(2^(4096k³+2))² 并取自然对数。
- **witness**　每个 k≥2 都有 k<n≤m<2n 的反例且 log n<10000k³。用 Bertrand 定理在给定阈值与它的两倍之间取素数。
- **choose-k**　对 c<1 和 N 可选 k≥max(2,N)，使 1−1/k>c。取 k>1/(1−c)。
- **all-density**　给定 c<1 和任意 N，可取 n>N 的完整设计，每个击中集都与某块相交 x>N 个点且 log n<10000x³。选取 k 并将上述交数下界代入立方。
- **no-bound**　对每个固定 c<1 都不存在统一的常数上界。以候选上界为 N。
- **block-design**　完整设计版本的全称命题为假。取 c=3/5。
- **partial-of-balanced**　任意两个不同块至多有一个公共点。否则该点对被覆盖两次。
- **no-partial-bound**　在部分设计中，对每个 c<1 也都不存在统一常数。应用完整设计反例和交集限制。
- **erdos-664**　部分设计的全称命题为假。取 c=2/5 复核原题。
- **cube-bound**　对每个 c<1，有任意大的完整设计，所有击中集都与某块相交超过 (log n/10000)^(1/3) 个点。在非负实数上比较立方。
