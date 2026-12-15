# 全直线列表的共点子族与整数分拆

取全部确定直线的非降点数列表 X，删除其中的 2 得多重集 M。设大直线为含至少三个配置点的直线。若某一实现有一个配置点在所有大直线上，则称 X 有共点见证。记关于 n 个点的此类列表数为 g(n)，全部列表数为 f(n)。C=π√(2/3)。见[参考资料](references.md)。

- **model**　把 n 的一份整数分拆映为一个 n+1 点配置。预留一个中心点 o，每个部件 k 对应一条过 o 的直线，在这条线上另放 k 个点。

## 复用几何、压缩与解析结果

- **all-rich-lines**　所有 k 富点直线构成有限集且满足上述两段界，k≥2。复用 erdos-733 中的 Miner733.all_rich_lines。
- **fresh-line**　有限点集之外存在整条不经过旧点的无限直线。复用 erdos-733-lower 中的 Lower733.fresh_line。
- **avoid**　任意给定无限直线上，总能选到一个新点，避开其他所有已由旧点确定的直线。复用 erdos-733-lower 中的 Lower733.avoid。
- **count-insert**　插入新点时，每条经过它的直线恰多一个点。复用 erdos-733-lower 中的 Lower733.count_insert。
- **recover**　将完整列表中过滤出至少 3 的项，恰好恢复多重集。复用 erdos-733-lower 中的 Lower733.recover。
- **finite-both**　两种列表集合都有限，且 f(n)≤d(n)。复用 erdos-733-lower 中的 Lower733.finite_both。
- **one-le**　对每个 n，f(n)≥1。复用 erdos-733-lower 中的 Lower733.one_le。
- **core-inj**　给定 n 后，完整列表可从 M 唯一恢复。复用 erdos-733-profile 中的 Profile733.core_inj。
- **bound**　分子 log f(n) 单调，a(n) 非负且全体有统一上界。复用 erdos-733-profile 中的 Profile733.bound。
- **limit-interval**　全序列子列极限组成闭区间。复用 erdos-733-profile 中的 Profile733.limit_interval。
- **part-log-limit**　log p(n)/√n→π√(2/3)。复用 partition-growth 中的 PartitionGrowth.log_limit。
- **part-one-le**　任意自然数至少有一个分拆。复用 partition-growth 中的 PartitionGrowth.one_le。

## 让各组共享同一个点

- **fresh-ray**　存在过 o 的无限直线，其上只有 o 一个旧点。先在不经过旧点的辅助线上选一个避开所有旧点对确定直线的新点，再与 o 连线。
- **add-ray**　沿指定直线添加 k 个点，保留全部旧点，且其他直线达到 3 点的情况和已有的大小不变。逐次排除旧点与其他确定直线，每次都记录旧点集包含在新点集内。
- **new-spoke**　新增一组 k 个点后中心不变。如果 k≥2，就向 M 新增一次 k+1。选一条只经过中心的直线，添加新点。原来的大直线都保留，且不会生成其他大直线。
- **build**　任一多重集可以按上述方式绕预先给定的中心实现。从单个中心点出发，对多重集归纳，每步加入一个部件。

## 从共点配置回到分拆

- **subset-full**　有共点见证的列表一定是全直线列表。忘掉中心点条件。
- **cost-bound**　若有共点见证，则 M 中各项 k 的 k−1 之和至多为点数减 1。每条大直线删除中心点。所得集合两两不交，且并集包含在所有非中心点中。
- **core-bound**　在 n+1 点上，有共点见证的列表满足费用不超过 n。过滤掉二点直线后应用上一步。
- **encode-decompose**　分拆中至少为 2 的部件正是 M 中各项减 1 后得到的多重集，其余用 1 补足。按大小拆开分拆，并利用部件和恢复 1 的重数。
- **encode-inj**　两个不同的 n 的分拆给出不同的 M。从编码重新得到全部部件，再用分拆外延性。
- **decode**　每项至少为 3 且费用不超过 n 的 M 都能编码为一份 n 的分拆。逐项减 1，加上 n 减去费用那么多个 1。
- **encoded-realization**　每个 n 的分拆都能通过完整的 n+1 点列表实现编码。选择全部至少含两个点的直线，再恢复 M。
- **characterize**　对已有的完整列表，存在共点见证当且仅当费用不超过 n。解码并重建另一个配置。由于 n+1 固定，压缩列表相同就意味着完整列表相同。
- **image-core**　共点列表的压缩像恰为分拆编码的值域。两个方向分别用解码和配置实现。
- **pencil-count**　g(n+1)=p(n)，且列表族有限。压缩映射和分拆编码都是单射，像集又相等。
- **full-lower**　对全部 n，p(n)≤f(n+1)。有共点见证的列表构成子集。

## 增长常数与开放问题边界

- **pencil-limit**　log g(n)/√n→C。代入 g(n+1)=p(n)，再用 √n/√(n+1)→1。
- **pencil-rate-le**　正点数下，共点列表的归一化对数不大于全体列表的。用包含关系与对数的单调性。
- **liminf-bound**　log f(n)/√n 的下极限至少为 C。利用有界性与下极限单调性。
- **lower-exp**　对每个 c<C，最终有 exp(c√n)<f(n)。利用共点列表的精确增长率。
- **improvement**　√2 log 4<2<C，严格改进先前的下界常数。对 π、√2 和 log 2 分别用显式界。
- **all-subsequences**　全序列任意收敛子列的极限都不小于 C。使用上一案例的聚点区间。
- **log-ratio-eq**　正点数上，数量比的对数等于两种计数的对数差。两个计数都为正。
- **ratio-criterion**　全体列表的归一化对数趋于 x 当且仅当 log(f(n)/g(n))/√n 趋于 x−C。加减已经收敛的共点列表归一化对数。
- **equality-criterion**　要证明全体的极限为 C，等价于证明相对增长的归一化对数趋零。取 x=C，等价命题的任一方向都没有被当作已知条件。
