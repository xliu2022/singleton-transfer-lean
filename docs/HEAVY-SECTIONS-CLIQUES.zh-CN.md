# 重坐标截面与精确团边缘分布

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

这一阶段完成原稿 `fu-lem:heavy-section` 和 `fu-lem:exact-marginals`。前一条从乘积中的一个独立集找到质量较大的坐标截面；后一条从高条件度数构造团的概率分布，使每个位置都保留原来的颜色分布。这两项结果为后面的乘积选择命题提供集中性和精确抽样工具。

所有 Lean 名称位于 `SingletonTransfer` 命名空间。有限概率、期望、核作用和边缘分布都用实际有限求和定义。

## 1. 重坐标截面的结论

设每个有限坐标空间有概率权重 \(\mu_i\)，每个核 \(K_i\) 非负、双随机，并且在零均值函数上的算子界至多为 \(\rho>0\)。在实际乘积权重和乘积核下，设 \(F\) 独立，\(\alpha=\mu(F)\)。若

\[
\alpha\ge24\rho^2,
\]

则存在实际的坐标 \(i\) 和颜色 \(a\)，使

\[
\mu_{-i}\{y:(a,y)\in F\}
\ge\frac14\left(\frac{\alpha}{\rho}\right)^{3/2}.
\]

最终入口为 `WeightedKernel.exists_heavy_coordinate_section`。结论直接使用实数幂，保留原稿的 \(24\) 和 \(1/4\) 常数。假设已经隐含指标集非空：空乘积核恒为一，没有正质量独立集。每个坐标允许使用不同的有限颜色类型。

## 2. 单坐标投影与高阶余项

`coordinateMean μ f i a` 表示固定第 \(i\) 个坐标为 \(a\) 后，对其余坐标独立求平均。代码采用等价的表达：先按完整乘积权重抽样，再把第 \(i\) 个坐标更新为 \(a\)。因此该定义在零权重颜色处也有明确意义。

对 \(f=1_F\)，定义

\[
g_i=\mathbb E[f\mid x_i]-\alpha,
\qquad g=\sum_i g_i,
\qquad h=f-\alpha-g.
\]

`Sections.lean` 证明每个 \(g_i\) 均值为零，\(h\) 的均值和每个单坐标平均也都为零，并给出正交恒等式

\[
\|f\|_2^2=\alpha^2+\|g\|_2^2+\|h\|_2^2,
\qquad \mathbb E[fg]=\|g\|_2^2.
\]

`HigherLevels.lean` 随后证明：只要一个函数的均值及所有单坐标平均都为零，实际乘积核就满足

\[
\|Kh\|_2^2\le\rho^4\|h\|_2^2.
\]

证明按坐标数归纳。剥离一个坐标后，先分出该坐标的平均与中心化余项。平均项交给归纳假设；余项在两个方向都中心化，因而可以连续使用两次零均值收缩。两部分在核作用前后都正交。

代码还证明核作用与单坐标平均交换。双随机性足以使不同层次的交叉项消失，因此这一段不要求核对称。

## 3. 从独立性和四阶矩得到重截面

记 \(W=\mathbb E g^2\)。独立性给出 \(\langle f,Kf\rangle=0\)。结合上述正交分解、零均值界和高阶界，得到

\[
\alpha^2\le\rho W+\rho^2\alpha,
\qquad
W\ge\frac{\alpha^2}{2\rho}.
\]

这里的谱不等式对应 `WeightedKernel.independent_spectral_lower_bound`。

取所有实际坐标截面质量的最大值 \(M\)。由 \(M\ge\alpha\) 和截面质量非负，\(|g_i|\le M\)。`IndependentMoments.lean` 从实际乘积求和证明

\[
\mathbb E g^4\le M^2W+3W^2.
\]

它先展开两个坐标函数之和的四次方，利用零均值消去混合奇次项，再对有限坐标集归纳。两次加权 Cauchy–Schwarz 还给出示性函数的 Hölder 形式

\[
(\mathbb E[1_Fg])^4\le\alpha^3\mathbb E g^4.
\]

于是 \(W^4\le\alpha^3(M^2W+3W^2)\)。条件 \(\alpha\ge24\rho^2\) 使 \(W^2\ge6\alpha^3\)，从而

\[
W^3\le2\alpha^3M^2,
\qquad
\alpha^3\le16\rho^3M^2.
\]

`HeavySectionNumeric.lean` 完成这个标量推导和实数幂转换；最终定理取达到 \(M\) 的具体坐标和颜色。

| 数学内容 | Lean 入口 |
|---|---|
| 单坐标平均 | `WeightedKernel.coordinateMean` |
| 正交平方范数分解 | `WeightedKernel.normSq_firstLevel_decomposition` |
| 高阶余项的 \(\rho^2\) 算子界 | `WeightedKernel.higherLevel_bound` |
| 独立集的谱不等式 | `WeightedKernel.independent_spectral_lower_bound` |
| 独立坐标和的四阶矩界 | `WeightedKernel.fourthMoment_coordinateSum_le` |
| 示性函数 Hölder | `WeightedKernel.indicator_holder_fourth` |
| 精确标量常数 | `WeightedKernel.heavySection_numeric` |
| 原稿重截面引理 | `WeightedKernel.exists_heavy_coordinate_section` |

## 4. 精确团边缘分布的结论

设 \(P\) 是 rainbow 的 \(k\)-ary palette，\(\mu\) 是概率权重。对每个正权重颜色，假设

\[
\frac1k\sum_sD_s(x)\ge1-\delta.
\]

当 \(2\le k\le u\) 且

\[
k!\,u\binom uk\delta<1,
\]

存在有序完全对称 rainbow \(u\)-团上的概率分布，使每个位置的颜色边缘分布**恰好**等于 \(\mu\)。论文的全局假设为 \(k\ge3\)，这里的形式化结论适用于 \(k\ge2\)。

最终入口是 `Palette.exists_exact_clique_marginals`。它返回实际函数
\(\nu:(\mathrm{Fin}\,u\to V)\to\mathbb R\)，证明其非负、总和为一，在团以外为零，并且

\[
\sum_{t:\,t_j=x}\nu(t)=\mu(x)
\qquad\text{对所有位置 }j\text{ 和颜色 }x.
\]

零权重颜色包含在结论中。`Palette.exists_exact_clique_marginals_of_optimal` 利用已证驻点等式，将条件度数假设换成最优权重，只留下参数条件
\(k!u\binom uk(1-\lambda(P))<1\)。

## 5. 固定颜色后的成团概率

`Palette.completeTuples P u` 要求每个单射 \(e:[k]\hookrightarrow[u]\) 都满足 \(t\circ e\in P\)。它对所有位置置换封闭。由于 \(P\) rainbow 且 \(2\le k\le u\)，任何两个位置都可以放入一个这样的单射，所以完整条件已经强迫 \(t\) 的所有颜色互异。

`fixedWeight` 是固定一个位置为 \(x\)、其余位置按 \(\mu\) 独立采样的实际概率权重。对某个单射 \(e\)：

- 若固定位置不在其像内，失败概率为 \(1-\Lambda_P(\mu)\)；
- 若固定位置是 \(e(s)\)，失败概率为 \(1-D_s(x)\)。

对全部固定位置求和，每个条件度数恰好出现一次。条件度数的下界积分后也给出 \(\Lambda_P(\mu)\ge1-\delta\)。因此每个单射的平均失败概率至多为 \(\delta\)。实际单射数正好是

\[
u(u-1)\cdots(u-k+1)=k!\binom uk.
\]

应用有限并事件界，再利用团事件的位置置换对称性，得到每个固定位置的成团概率至少为

\[
1-k!\binom uk\delta>1-\frac1u.
\]

这里完整保留了原稿的常数。重复颜色已经造成某个单射的失败，没有额外的碰撞损失。

## 6. 从高成团概率得到精确边缘

`WeightedKernel.exists_exact_marginals` 是可独立复用的有限结论：对一个位置置换封闭的元组集合，只要固定任一正权重颜色后，成功概率都严格超过 \(1-1/u\)，就存在具有所需精确边缘的分布。

证明先把每个成功元组变成其颜色的经验分布，并证明 \(\mu\) 属于这些经验分布的有限凸包。若不属于，闭凸集分离给出一个势函数。取它在正支撑上的最小值，再平移并截断到非负部分，得到一个在某个正权重颜色处为零的非负代价函数。

分离不等式要求每个成功元组的总代价有统一严格下界；固定上述零代价颜色后，Markov 型有限求和估计又迫使成功概率低于 \(1-1/u\)，矛盾。这个处理同时覆盖零权重颜色和平均代价为零的边界情形。

最后提取实际凸组合系数，并对每个成功元组的 \(u\) 个循环移位取平均。每个位置恰好看见原元组的每个颜色一次，因而所有位置都具有边缘 \(\mu\)。代码通过实际的权重推送合并重复出现的元组。

| 数学内容 | Lean 入口 |
|---|---|
| 固定坐标的抽样权重 | `WeightedKernel.fixedWeight` |
| 单射限制的固定/独立抽样公式 | `WeightedKernel.sum_fixedWeight_mul_restrict_hit`、`sum_fixedWeight_mul_restrict_miss` |
| 完全元组必然 rainbow | `Palette.IsCompleteTuple.injective` |
| 保留精确常数的成团概率 | `Palette.fixedSuccess_completeTuples_ge` |
| 经验分布的凸包成员关系 | `WeightedKernel.mem_convexHull_tupleEmpirical` |
| 抽象精确边缘定理 | `WeightedKernel.exists_exact_marginals` |
| 原稿精确团边缘引理 | `Palette.exists_exact_clique_marginals` |
| 最优权重版本 | `Palette.exists_exact_clique_marginals_of_optimal` |

## 7. 后续接口

第五阶段已经接通混合核、独立集界、重坐标截面和精确团边缘分布。第六阶段进一步完成原稿 `fu-lem:moments`：实际碰撞概率与两项 Bonferroni 给出最优颜色权重和二阶矩的严格界，再由有限 Cauchy–Schwarz 推出小颜色集的质量界。其常数、假设和完整证明链见 `OPTIMAL-MOMENTS.zh-CN.md`。本篇第 3 节记录的独立坐标和四阶矩仍是重截面证明的组成部分。

第七阶段完成 `fu-lem:budget`，保留实数幂阈值 \(2^{-8b^2}\) 和结论中的系数 \(4\)。其 palette 应用取 \(b=k\)、\(x_i=n_i/q\)，直接使用已证明的小颜色集质量界，得到某个坐标承担至少 \((1-4\kappa)q\) 的根预算。\(n_i\) 计算分配到该坐标的根数，\(S_i\) 只收集不同的切片颜色，因而多个根使用同一颜色时仍只在切片质量中计入一次。实数和自然数 \(q\) 的接口都已接入；完整说明见 [COORDINATE-BUDGET.zh-CN.md](COORDINATE-BUDGET.zh-CN.md)。

第八阶段已将这些结果与具体兼容关系、根纤维和坏线接通，完成 `fu-prop:selector`。原稿的 \(Q(k,h)\) 同时供应重截面条件与团抽样条件，完整证明链见 [PRODUCT-SELECTOR.zh-CN.md](PRODUCT-SELECTOR.zh-CN.md)。后续需要完成有限目录及守卫构造，再连接普通 Turán 密度接口。

本轮增量源码编译、公理依赖及所有审计目标的空内核重放记录见 `verification/final-summary.json`、`verification/build-results.json` 和 `verification/kernel-replay.json`。
