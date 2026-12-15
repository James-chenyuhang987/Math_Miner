# 12 · Erdős #448 的对数渐近、分布与唯一性

[案例](../examples/erdos-448-asymptotic/README.md) · [资料归属](../examples/erdos-448-asymptotic/references.md) · [Lean 回执](../verified/erdos-448-asymptotic/receipt.json)

利用 @deepqntm 的周期类构造，把指数网格下界从上密度改到下密度。复用既有的前缀估计，将严格乘法事件和非严格比值事件的上下密度同时夹到对数指数 1。零点按单点误差处理。

结合 Ali Uyar 的碰撞与相位混合引理，先落实 Hall–Tenenbaum 的连续点分布，再从下分布函数的右极限构造概率测度。证明该测度由连续点的密度条件唯一确定。严格事件与非严格事件在同一可数例外集外有相同密度。分布函数在零点连续，并满足精细对数上界。尚未判定其他点的连续性。

23 块一次通过。并发峰值 2，提交检查覆盖 52.44 秒，单块检查时间合计 100.81 秒，不含准备、终验和模块重放。13 个独立目标为 exact，11 个模块通过 leanchecker，目标公理仅有标准三项。没有运行 Lake Comparator。以上用时只描述本次运行。
