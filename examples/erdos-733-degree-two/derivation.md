# Erdős #733 · 每点至多属于两条大直线时的精确增长常数

记 p(N) 为 N 的整数分拆数，f(n) 为 n 点确定的完整列表数，h(n) 为每个配置点至多属于两条大直线的见证所能生成的列表数。大直线含至少三个配置点。记 C=π√(2/3)。本例直接用平面点集构造证明 log h(n)/√n→C√2，再推出全部列表的下界。详见[参考资料](references.md)。

- **model**　用最大正方形分解 N=m⁶ 的一份分拆。以最大正方形边长和粗略分组作为公共信息，将同一组的两份分拆分别放进主线与副线。

## 复用已有的验收结果

- **strip-height**　去零并将其他部件减一后，高度函数左移一项。复用 erdos-733-crossings 中的 Cross733.strip_height。
- **strip-sum**　减去的总量等于正部件个数。复用 erdos-733-crossings 中的 Cross733.strip_sum。
- **range-zero**　0 到 k 的多重集可写成 0 与 1 到 k 的并。复用 erdos-733-crossings 中的 Cross733.range_zero。
- **strip-card**　新部件数等于原部件数减去零项数。复用 erdos-733-crossings 中的 Cross733.strip_card。
- **zero-strip**　当 k 为零时只能出现零部件。复用 erdos-733-crossings 中的 Cross733.zero_strip。
- **strip-bound**　剥去一层使最大许可部件也减少一。复用 erdos-733-crossings 中的 Cross733.strip_bound。
- **pair-count**　有限参数集若到主副线合并列表的映射为单射，则其基数不超过 h(n)。复用 erdos-733-crossings 中的 Cross733.pair_count。
- **sandwich**　每个 n 都有 1≤h(n)≤f(n)，且列表族有限。复用 erdos-733-crossings 中的 Cross733.sandwich。
- **upper**　h(n)≤p(2n)。复用 erdos-733-crossings 中的 Cross733.upper。
- **part-log-limit**　log p(n)/√n→π√(2/3)。复用 partition-growth 中的 PartitionGrowth.log_limit。
- **part-one-le**　任意自然数至少有一个分拆。复用 partition-growth 中的 PartitionGrowth.one_le。
- **bound**　分子 log f(n) 单调，a(n) 非负且全体有统一上界。复用 erdos-733-profile 中的 Profile733.bound。
- **bracket**　对每个 n≥s(N)，存在 i≥N 使 s(i)≤n<s(i+1)。复用 erdos-733-profile 中的 Profile733.bracket。
- **log-ratio-eq**　正点数上，数量比的对数等于两种计数的对数差。复用 erdos-733-pencil 中的 Pencil733.log_ratio_eq。
- **pencil-limit**　log g(n)/√n→C。复用 erdos-733-pencil 中的 Pencil733.pencil_limit。

## 最大正方形

- **height-le**　高度 H(S,i) 计数多重集 S 中大于 i 的项。过滤后项数不增。
- **jump**　H(S,i) 与 H(S,i+1) 的差是 i+1 的重数。对部件逐项比较。
- **square-side**　存在 k 使大于 k 的部件至多 k 个，不小于 k 的部件至少 k 个。取满足 H(S,k)≤k 的最小下标。
- **split-square**　任意输入可写成 k 行各加 k 格后的多重集与下部 V 的并，V 中每项至多为 k。取全部严格大于 k 的部件，再补足若干个 k。减去 k 得长为 k 的右侧行长 U，允许有零。
- **cost-square**　右侧面积、下部面积、正方形面积相加等于总面积。逐项求和，U 恰有 k 项。

## 恢复转置与奇偶标签

- **height-anti**　高度随阈值单调不增。提高阈值只会删掉部件。
- **columns-step**　前 k+1 个列高中，去掉首列等价于对各行剥去一格。分离下标 0，再用高度平移。
- **columns-sum**　当各行不超过 k 时，前 k 列的高度之和等于总面积。按列数归纳，删去首列后面积恰减少首列高度。
- **head-max**　首列高度是所有列高的上界。使用高度单调性。
- **column-recovery**　相同列高多重集可以恢复全部正行长。首列都取最大值。移除首列后归纳，利用剥去后的总行数还原零项。
- **columns-inj**　若还知道原行数，则可恢复包括零项的全部行长。原行数减去正行数便是零项重数。
- **card-weight**　每个部件至少有 b 格时，b 乘部件数不超过总面积。逐项求和。
- **arm-bounds**　U 中各项至多为 N，V 中各项为正，且至多有 N 个。利用输入分拆的正性与面积公式。
- **tag-mass**　给右侧前 N 列高度 j 编码为 2j，给下部行长 j 编码为 2j−1。所有标签不超过 2k，总和不超过 2(N−k²)。正的下部行长保证奇数编码有效。标签总数至多 2N，允许零值。
- **split-tags**　偶数标签恰好来自右侧。下部行长严格为正，故减一不会在自然数中截断。
- **recover-tags**　知道 k 和所有标签即可恢复原分拆。分离奇偶项，偶数项除二后恢复 U，奇数项加一除二后恢复 V。

## 保留少量公共信息

- **side-le**　正方形边长 k 不超过 m³。利用 k²≤m⁶。
- **unmod**　在闭区间 0 到 R 中，模 R+1 相同意味着数值相同。用来核对 Fin 编码范围。
- **key-count**　公共信息的可能数为 L(m)=(2m⁶+1)^(3m²+2)。编码 k、每个小于 m² 的标签的重数，以及大标签在阈值 0,m,…,2m³ 处的高度。
- **aligned**　同组的 k、小标签重数和各指定高度相等。每个字段都没有超出取值范围。
- **high-inj**　同组内保留所有至少为 m² 的标签即可无损恢复。用公共信息补回小标签。
- **shift-height**　所有标签减去 m 后，高度阈值增加 m。直接检查自然数减法的截断。
- **dominance**　同组内取第二份大标签全部减 m，得到的每层高度不超过第一份的大标签高度。阈值 i 与 i+m 之间总有一个被记录的 m 的倍数。超过最大标签时高度为零。

## 将一对输入放进同一列表

- **high-bound**　大标签的个数不超过 2m⁴。每个大标签至少为 m²，总面积至多为 2m⁶。
- **main-cost**　取 2k+3 条主线，主线的固定费用为 2k²+11k+12。展开二项式系数。
- **afford**　主线使用第一份大标签，副线使用第二份大标签分别减 m，副线基数取 m+3。所需点数不超过 B(m)=2m⁶+40m⁵。主线的 2k² 与标签总和合计至多 2m⁶。副线额外费用至多 (m+3)·2m⁴，剩余项用 k≤m³ 控制。
- **shift-back**　副线大小等于第二份大标签加 3。因标签至少为 m² 且 m²≥m，先减 m 再加 m+3 无损。
- **discern**　副线大小至多 2k+3，主线大小至少 2k+5。过滤主副线的合并列表，恰好取出副线。
- **high-big**　从主线大小列表可恢复第一份大标签。去掉统一偏移后用列高恢复正部件，大标签均为正。
- **pair-inj**　同组内任意有序输入对的合并列表编码为单射。先恢复副线，再消去副线多重集并恢复主线。两份小标签均由公共信息补齐。
- **double-family**　若一组有 T 份互异标签，则至少有 T² 份受限列表。同组内任取有序对，利用逐层支配条件和费用公式调用平面构造。
- **large-fiber**　有限集合按键分组后，最大组的大小至少为平均大小。用实数商避免向下取整。
- **fiber-design**　存在一组可恢复标签，其数量乘以 L(m) 至少为 p(m⁶)。对每份分拆选择一种正方形分解，按上述公共信息分组。
- **finite-bound**　m≥1 且 n≥B(m) 时，p(m⁶)²≤L(m)²h(n)。在所选的一组中任取有序对，点数不足 n 时可补点。

## 从离散费用推到所有点数

- **log-cost**　log L(m)/m³ 趋于零。上界取 5(log 3+6 log m)/m。
- **budget-scale**　√B(m+1)/m³ 趋于 √2。除以 m⁶ 后再开方。
- **growth-scale**　log p(m⁶)/m³ 趋于 C。在分拆渐近式中代入 m⁶。
- **lower-scale**　2(log p(m⁶)−log L(m))/√B(m+1) 趋于 C√2。分子分母同时除以 m³。
- **log-estimate**　log h(n) 至少为 2(log p(m⁶)−log L(m))。核对所有对数参数为正后对有限界取对数。
- **allowance-strict**　点数预算 B(m) 严格递增。两个正系数幂函数均严格递增。
- **lower-eventually**　任意小于 C√2 的常数最终都小于 log h(n)/√n。取 B(m)≤n<B(m+1)，用后一端点的平方根控制分母。
- **upper-scale**　log p(2n)/√n 趋于 C√2。在分拆渐近式中代入 2n。
- **exact-limit**　log h(n)/√n 趋于 C√2。用受限列表的 p(2n) 上界与上一步下界夹逼。

## 全部列表与共点列表

- **improved**　C<C√2。C 正且 √2>1。
- **rate-compare**　受限列表数不超过全部列表数。两者都为正，取对数保序。
- **full-bound**　全部列表的归一化对数下极限至少为 C√2。用受限子族极限和已知全局上界。
- **full-growth**　每个 c<C√2 最终都有 f(n)>exp(c√n)。从已证明的最终下界取指数。
- **full-not-pencil**　全体列表不可能以 C 为归一化对数极限。若收敛到 C，下极限与更强下界矛盾。
- **ratio-gap**　全体列表数与共点列表数之比的归一化对数下极限至少为 C√2−C。以受限列表下界减去共点列表的已知极限。
- **ratio-not-zero**　第 29 批提出的比值趋零条件不成立。下极限严格为正。
- **evaluate**　C√2=2π/√3。化简正平方根。
- **value**　受限列表的归一化对数极限为 2π/√3。代入化简后的常数。
- **value-bound**　全部列表的归一化对数下极限至少为 2π/√3。代入化简后的常数。
- **gap-positive**　上述比值的归一化对数下极限严格大于 1。用 C<2.58 和 2π/√3>3.6 验证。
