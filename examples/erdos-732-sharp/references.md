# 资料对应与许可

- [Erdős #732](https://www.erdosproblems.com/732)同时提出刻画问题与计数问题。这里研究计数。沿用[早期案例](../erdos-732/README.md)的非增顺序，同一个重数向量只记录一次。换成非降顺序可将列表反转。
- [Noga Alon，Blocking partial designs and block-compatible sequences](https://web.math.princeton.edu/~nalon/PDFS/remark191.pdf#page=3)的定理 2.3 给出射影平面构造。第 3 节给出同阶计数上界。这里复用平面构造和单调性。对大块超额的估计、按不同进位制记录重数、用奇偶数合并两类商以及精确首项常数的合成均是本项目的推导，不主张优先权。
- [原案例的正式验收](../../verified/erdos-732/receipt.json)给出两块相交界、平面下界与扩点单调性。[Ding 的基础模块](../erdos-732/LeanProject/ErdosProblems/P732/Basic.lean)定义两两平衡设计，[二项式估计](../erdos-732/LeanProject/ErdosProblems/P732/Asymptotics.lean)给出幂下界。这些模块沿用[原 MIT 许可](../erdos-732/LICENSE.upstream)。
- 复用 [Erdős 整数分拆案例](../partition-growth/README.md)中由公式 (4) 得到的上界。该模块只承担分拆数估计，不涉及设计构造。
- 素数区间依赖 [PNT+](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/80c12dfd932e99874e004d65537c57ef6421ff2b) 在 Lean 4.30.0 下的 [Wiener–Ikehara 推论](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/80c12dfd932e99874e004d65537c57ef6421ff2b/PrimeNumberTheoremAnd/Wiener.lean#L2446-L2461)和 [Chebyshev 函数渐近](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/80c12dfd932e99874e004d65537c57ef6421ff2b/PrimeNumberTheoremAnd/Consequences.lean#L177-L185)。仅用任意两个固定比例之间最终有素数，不依赖显式素数间隔界。

## 源码重建

[sources.lock.json](sources.lock.json)固定八个 PNT+ 源文件、提交、截取区间、文本替换和变换前后的 SHA-256。移除 Architect 的蓝图标注。Wiener 选择到 WeakPNT 为止的证明，略过第 299–385 行中不参与这条证明的另一组衰减界，包含两处未完成的引理及其使用者。实际证明保留第 386 行起的 Sobolev 估计。Consequences 只取导入、记号和导出 Chebyshev 渐近所需的引理。三份裁剪过的文件首行标注了处理方式。其余五份保持原样。[许可文件](LICENSE.upstream)同时列出原设计的 MIT 与 PNT+ 的 Apache 2.0 条款。

取回外部源码只验证文件摘要。数学依赖在实际编译、传递公理审计和重放时另查。独立题面只导入原设计的 Basic，不导入解答、PNT+ 或整数分拆证明。
