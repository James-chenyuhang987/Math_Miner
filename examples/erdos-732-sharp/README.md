# Erdős #732 · 块相容列表计数的精确首项常数

[独立题面](target-spec.lean) · [证明依赖图](PROOF_GRAPH.md) · [逐步推导](derivation.md) · [来源与许可](references.md) · [小规模枚举](check_small.py)

设 $F(n)$ 是在 $n$ 个点上可实现的非增块大小列表数。每个块至少有两个点，每对不同点恰好同属于一个块。即使存在多个实现，同一张列表只计一次。

## 结论

[原案例](../erdos-732/README.md)已验证 $\log F(n)=\Theta(\sqrt n\log n)$。在同一计数定义下，**Sharp732.exact_constant** 确定了首项系数。下文的 $\log$ 均为自然对数。

$$
\lim_{n\to\infty}\frac{\log F(n)}{\sqrt n\log n}=\frac12.
$$

对每个 $n\ge1$，还有显式上界

$$
F(n)\le \exp\!\left(\sqrt n\left(\tfrac12\log n+2\log 4+3+2\pi\right)\right).
$$

对任意固定 $0<a<1$，所有充分大的整数 $n$ 均满足

$$
F(n)\ge \exp\!\left(\sqrt n\left(\tfrac a2\log n+a\log a\right)\right).
$$

下界开始成立的规模可能随 $a$ 变化。上述结果没有给出 $F(n)$ 本身的等价式，也没有刻画给定列表是否可实现。不主张首创性。

## 上界的关键在于只保存超出的部分

令 $s=\lceil\sqrt n\rceil$，记列表为 $(x_i)$。先验证两个有限组合估计。

1. 因为每对不同点只出现一次，$\sum_i x_i^2\le 2n^2$。Lean 中把点和块互换，通过点度的二次矩得到这个界。
2. 取大小超过 $s$ 的全部 $b$ 个块，设总大小为 $S$。任意两块至多相交一点。点度平方和至多为 $S+b^2$，由 Cauchy 不等式得到 $S^2\le n(S+b^2)$。若 $S>bs+n$，则 $S(S-n)>b^2s^2\ge nb^2$，矛盾。因此 $\sum_i\max(x_i-s,0)\le n$。

把大小 $k$ 出现的次数记为 $m_k$。用以下规则把每个 $m_k$ 拆成余数与商，每一单位商向分拆加入一个部件。

| 块大小 | 基数 | 保存的余数 | 每一单位商的部件 |
| --- | --- | --- | --- |
| $2\le k\le s$ | $\lfloor s^2/k\rfloor+1$ | $m_k$ 除以基数所得余数 | $2k-1$ |
| $k>s$ | $1$ | 恒为 $0$ | $2(k-s)$ |

小块部件总和至多为 $2\sum_k m_k k^2/n\le4n$，大块部件总和至多为 $2n$。用 $1$ 补齐到 $6n$。解码时去掉所有 $1$，看奇偶就能区分两类部件，再从部件大小读出 $k$，数出商，结合余数还原 $m_k$。非增顺序确保列表唯一。

例如 $n=9$ 时，取一个四点块，其余点对各自成块。此时 $s=3$，$m_2=30$、$m_4=1$。二点块的基数为 $5$，商为 $6$，余数为 $0$，产生六个 $3$。四点块产生一个 $2$。最后加入 $34$ 个 $1$，恰好组成 $54$ 的一个分拆。

令 $D(s)$ 表示余数向量总数，计入一个无需使用的 $k=1$ 坐标。各基数乘对应的 $k$ 后都不超过 $2s^2$，故 $D(s)s!\le(2s^2)^s$。再用 $s^s/s!\le e^s$ 与[已验收的分拆上界](../partition-growth/README.md)得到

$$
F(n)\le D(s)p(6n)\le (2s)^s e^s e^{2\pi\sqrt n}.
$$

因此，只有余数向量贡献 $\sqrt n\log n$ 阶的项。整数分拆及取整的对数代价均为 $O(\sqrt n)$。

## 下界如何覆盖任意充分大的 n

复用 [Alon 的构造](https://web.math.princeton.edu/~nalon/PDFS/remark191.pdf#page=3)。给定 $0<a<1$，在 $a$ 与 1 之间选择两个常数 $b<c$。由 [PNT+ 的 Chebyshev 函数渐近](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/80c12dfd932e99874e004d65537c57ef6421ff2b/PrimeNumberTheoremAnd/Consequences.lean#L177-L185)，区间 $(b\sqrt n,c\sqrt n]$ 对充分大 $n$ 含素数 $q$。此时 $a\sqrt n+2\le q$ 且 $q^2+q+1\le n$。扩点单调性和二项式下界给出 $F(n)\ge q^{q-2}$。这证明了带参数的下界。让 $a$ 任意接近 1，即可与上界合成所述极限。

## 验收与复现

Math Miner 在 Lean 4.30.0 下首轮通过 22 个任务。36 条声明中有 6 条复用、4 条衔接和 26 条新证明。14 项独立题面通过，另有 [9 项补充检查](statement-check.lean)。传递公理只用项目白名单。38 条直接依赖与预检全部相同，26 个项目模块逐一重放通过。未运行 Comparator。

在干净副本中调整任务顺序后，成品、验收回执与实际依赖记录逐字节相同。随后从空环境重放了 Solution 及导入的全部声明。见[复核记录](../../docs/replay-imports.md#已实际复核的案例)。

另用 `python3 examples/erdos-732-sharp/check_small.py` 独立枚举。每次选第一个尚未覆盖的点对，遍历可以覆盖它且不重复覆盖其他点对的块，递归至所有点对都被覆盖。将每个列表排序、去重。对表中每个列表，检查从向上取整的平方根至 $n+1$ 之间的全部整数阈值。每次均可完整解码。表中数字来自 Python 枚举，Lean 验收覆盖上面的通用不等式和极限。

| 点数 $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 列表数 $F(n)$ | 1 | 1 | 2 | 3 | 5 | 9 | 17 | 29 | 56 |

[sources.lock.json](sources.lock.json)记录 PNT+ 的固定版本。若已有[相应提交的源码](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/80c12dfd932e99874e004d65537c57ef6421ff2b)，可在取回步骤加 `--from-dir` 并指定含有 `PrimeNumberTheoremAnd/` 的目录。

[Lean 成品](../../verified/erdos-732-sharp/Solution.lean) · [验收回执](../../verified/erdos-732-sharp/receipt.json) · [实际依赖](../../verified/erdos-732-sharp/dependencies.json) · [公理](../../verified/erdos-732-sharp/axioms.log) · [文件清单](../../verified/erdos-732-sharp/manifest.json)

从项目根目录执行以下命令。首条 Python 命令可单独离线核对归档。整案复现时请使用新的运行目录。

```sh
P=examples/erdos-732-sharp
R=.math-miner/erdos-732-sharp-replay
A=verified/erdos-732-sharp
python3 -m math_miner check-archive "$P" "$A" --require-manifest
python3 -m math_miner fetch "$P"
python3 -m math_miner prepare "$P" "$R"
python3 -m math_miner replay "$R" "$P/proofs" --jobs 2 --order depth
python3 -m math_miner trace "$R" --strict
python3 -m math_miner check-archive "$P" "$A" --run "$R" --require-manifest
```

若要复现额外的空环境重放，整案验收后再运行 `python3 -m math_miner replay-imports "$P" "$R" "$A" --timeout 3600`。

### 从 GitHub 源码包恢复模块

如果逐文件下载超时，可以用 [GitHub 源码包](https://codeload.github.com/AlexKontorovich/PrimeNumberTheoremAnd/tar.gz/80c12dfd932e99874e004d65537c57ef6421ff2b)替代上面的 `fetch` 步骤。已有对应源码包时直接执行最后一条命令，将参数换成本地文件路径。按锁文件核对八个模块后，从 `prepare` 继续。

```sh
P=examples/erdos-732-sharp
REV=80c12dfd932e99874e004d65537c57ef6421ff2b
SRC=$(mktemp -d)
curl -fLsS --max-time 120 "https://codeload.github.com/AlexKontorovich/PrimeNumberTheoremAnd/tar.gz/$REV" -o "$SRC/pnt.tar.gz"
python3 -m math_miner fetch "$P" --from-tar "$SRC/pnt.tar.gz"
```

工具只从包内读取符合锁定路径的普通文件，包内第一级目录应为仓库名、连字符和完整提交号。不必手动展开目录。每个模块检查原始 SHA-256，再按行号和替换规则生成源码，核对第二份摘要后写入缓存。已经缓存且摘要匹配的文件会保留。`--from-tar` 与 `--from-dir` 均为离线操作，缺少所需文件时不会改为联网下载。跨仓库的案例可以为每份包分别指定一次 `--from-tar`。
