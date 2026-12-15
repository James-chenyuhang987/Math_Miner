# Erdős #448 的尾部指数与极限分布

给整数 $n$ 的所有正因子按 $[2^k,2^{k+1})$ 分桶，$\tau^+(n)$ 是占到的桶数，$\tau(n)$ 是因子数。令 $R(n)=\tau^+(n)/\tau(n)$。沿用 Lean 在零点的除法约定，$R(0)=0$。记

- $A_x=\{n:\tau^+(n)<x\tau(n)\}$。
- $B_x=\{n:R(n)\le x\}$。
- $d_-,d_+$ 分别表示 $[0,N)$ 内所占比例的下极限和上极限。

[旧案例](../erdos-448/README.md)给出了否定原猜想所需的上界。这一轮加上匹配的下界、分布和唯一性。

## 结果

1. 对 $D=d_- A,d_+ A,d_- B,d_+ B$ 都有
   $$\lim_{x\downarrow 0}\frac{\log D(x)}{\log x}=1.$$
   对任意 $p>1$，充分小的 $x>0$ 有 $x^p\le d_- A_x$。严格事件的区间版同样满足上密度对数极限。这些结论控制指数，不能推出 $D(x)/x\to 1$。
2. 存在唯一的概率测度 $\mu$，其分布函数 $F$ 在每个连续点 $x$ 满足 $dB_x=F(x)$。它满足 $\mu((0,1])=1$，$F$ 在 0 连续，每个正实数 $x$ 都有 $F(x)>0$。
3. 所有阈值同时满足
   $$F(x-)\le d_- A_x\le d_+ A_x\le d_+ B_x\le F(x).$$
   因此去掉同一至多可数例外集后，$A_x,B_x$ 都有自然密度且相等。没有断言所有点连续，也没有确定跳跃点集合。
4. $F(x)=O(x\log(2/x))$，且 $\log F(x)/\log x\to1$。测度唯一性仅使用连续点处非严格事件的密度条件。

## 怎么证明

[原论文与 Lean 来源](references.md) · [逐步推导](derivation.md) · [计划图](PROOF_GRAPH.md) · [实际依赖](../../verified/erdos-448-asymptotic/dependencies.json)

- 下界的关键是把不交的周期类放进严格事件。周期类并本身有密度，因此可以下界整个事件的 **liminf**。在指数网格上先留下指数余量，再向上取整，连续阈值的每一点都能用到下界。
- 上界从旧案例的三条接口及其计划依赖闭包提取 37 条声明。$n=0$ 在比值事件和正整数事件中有差异，先以 $1/N$ 控制再取极限。$n=6$ 时 $R=3/4$，正好检验严格和非严格的区别。
- 分布用碰撞估计、相位混合和平滑部分的水平集密度。先得 $G(x)=d_-B_x$，再以右极限 $F(x)=G(x+)$ 构造 Stieltjes 测度。两个候选分布在稠密的共同连续点上一致，右连续性给出逐点相等。

## 验收与重放

50 个数学节点、60 条声明（8 条复用、8 条衔接、44 条新写）、23 个任务块。分类描述此案例所做的 Lean 工作。数学思路与外部证明的归属见资料页。

[13 个独立目标](target-spec.lean) · [边界检查](statement-check.lean) · [成品](../../verified/erdos-448-asymptotic/Solution.lean) · [回执](../../verified/erdos-448-asymptotic/receipt.json) · [公理](../../verified/erdos-448-asymptotic/axioms.log) · [模块重放](../../verified/erdos-448-asymptotic/leanchecker-modules.log)

从项目根目录执行，保留旧案例和归档目录。下载前可审阅 [来源锁](sources.lock.json)。本例没有将两份外部完整源码纳入仓库。

```sh
P=examples/erdos-448-asymptotic
R=.math-miner/reproduce-448-tail
python3 -m math_miner fetch "$P"
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P"/proofs --jobs 2 --keep-going
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" verified/erdos-448-asymptotic --run "$R"
```

两个源文件来自不同仓库。离线时可在 fetch 后加 `--from-dir DIR`，分别按来源锁内的 `path` 与 `origin.path` 摆放原件。已有同版本 Lake 工程可在 prepare 后加 `--reuse-dependencies PROJECT`。Lean 4.30.0，Mathlib c5ea00351c28e24afc9f0f84379aa41082b1188f。13 个目标均限于 propext、Classical.choice、Quot.sound。此次未运行 Lake Comparator。
