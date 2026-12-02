# 加权乘积：准备引理、混合核与重截面

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

截至第八阶段，已经从实际的有限 palette 和概率权重出发，完成 rainbow 复制、最小最优支撑、驻点等式、加权 Hall 运输、混合核、任意有限乘积中的独立集估计、重坐标截面、精确团边缘分布、最优权重矩引理、坐标预算引理，以及完整乘积选择命题。本篇记录加权准备与各基础引理；它们如何在原稿 \(Q(k,h)\) 下接成 `fu-prop:selector`，见 [PRODUCT-SELECTOR.zh-CN.md](PRODUCT-SELECTOR.zh-CN.md)。

下文的 Lean 名称都位于 `SingletonTransfer` 命名空间。palette 的允许元组有顺序；`Rainbow` 表示每个允许元组的颜色互异。概率权重允许有零值；混合核定理使用正权重，因此先限制到最优权重的正支撑。

## 1. 精确的复制误差

`Palette.rainbowBlowup P L` 将每个颜色复制成 `L` 份，并只保留颜色互异的允许元组。它的颜色类型是实际的 `V × Fin L`，投影给出同态

\[
P^{[L]}\longrightarrow P.
\]

对每个正整数 \(L\)，已经证明

\[
\lambda(P)-\frac{\binom{k}{2}}{L}
\le\lambda(P^{[L]})\le\lambda(P).
\]

下界把原权重平均分给各份副本。碰撞事件按坐标对 \(i<j\) 索引；Lean 中直接计算这个索引集有 \(\binom{k}{2}\) 个元素，再应用有限并事件界。上界来自投影同态的 Lagrangian 单调性。

同样的计数改进了固定根的普通超图逼近：只复制数据颜色、保留原来的 \(q\) 个根时，误差也可取 \(\binom{k}{2}/L\)。原有 \(k^2/L\) 接口继续保留，新的较强接口带 `_choose` 后缀。

| 结论 | Lean 声明 |
|---|---|
| 一般碰撞质量界 | `Palette.collisionMass_le_choose` |
| rainbow 复制的两个 Lagrangian 界 | `Palette.lagrangian_rainbowBlowup_bounds` |
| 复制后的实际投影同态 | `Palette.rainbowBlowupHom` |
| 保持每个禁用同态条件 | `Palette.HomFree.rainbowBlowup` |
| 固定根的精确碰撞常数 | `Palette.weightedValue_simpleRootExtension_blowup_ge_choose` |
| 固定根的 Lagrangian 下界 | `Palette.lagrangian_simpleRootExtension_blowup_ge_choose` |

这些有限估计也包含 \(k=0,1\) 时碰撞常数为零的情形。固定根的 Lagrangian 下界使用非空数据颜色集；一般 rainbow 复制的界采用工程已有的空颜色集约定。

## 2. 最小最优支撑与实际的诱导 palette

在所有达到 \(\lambda(P)\) 的概率权重中，可以选取正支撑大小最小的一个。若 \(P\) 是 rainbow，则支撑中的每一对不同颜色都被一个**完全位于支撑内**的允许元组覆盖。

证明考虑两个未被共同覆盖的正权重颜色 \(x,y\)。保持 \(w(x)+w(y)\) 不变时，目标多项式对二者的分配是仿射的。至少一个端点分配不减小目标值，并删去一个正权重颜色，与支撑最小矛盾。遇到支撑外颜色的元组因含零权重而不贡献目标值；这一点保证结论在删去所有零权重颜色后仍然成立。

`Palette.exists_pairCovered_induced_optimum` 给出实际的有限集合 \(S\) 和 \(S\) 上的权重，而不只给出原颜色集上的一个性质：

\[
w(x)>0\quad(x\in S),\qquad
\Lambda_{P[S]}(w)=\lambda(P[S])=\lambda(P),
\]

并且 \(P[S]\) 本身 pair-covered。该结论要求原颜色集有限非空；\(\lambda(P)=0\) 的情形也包含在内。

## 3. 条件度数、Euler 恒等式与驻点

`Palette.conditionalDegree P w s x` 直接按允许元组求和，表示在位置 \(s\) 固定颜色 \(x\) 后，其余位置的加权质量。`totalDegree` 是所有位置的条件度数之和。

工程证明了沿任意权重方向的一元导数公式，以及 Euler 恒等式

\[
\sum_x w(x)\sum_sD_s(x)=k\Lambda_P(w).
\]

在两个正权重坐标间转移足够小的质量，仍留在概率单纯形内。最优性使该方向的导数为零，所以所有正权重颜色的总条件度数相同。再代入 Euler 恒等式，得到

\[
\sum_sD_s(x)=k\lambda(P),
\qquad
\frac1k\sum_sD_s(x)=\lambda(P)\quad(k>0).
\]

驻点结论不要求 palette 对称或 rainbow。对 rainbow palette，还通过其余位置向 \(V\setminus\{x\}\) 的实际赋值计数，证明

\[
D_s(x)\le(1-w(x))^{k-1}.
\]

因此，最优权重中的每个正权重颜色满足

\[
\lambda(P)\le(1-w(x))^{k-1}\quad(k>0).
\]

这是原稿 `fu-lem:moments` 的第一步；第六阶段已将它与碰撞计数接通，证明最优颜色权重和二阶权重和的完整界，见第 10 节。第五阶段证明的独立坐标和四阶矩界用于重截面，见第 9 节。

| 结论 | Lean 声明 |
|---|---|
| 方向导数 | `Palette.hasDerivAt_weightedValue_line` |
| Euler 恒等式 | `Palette.sum_weight_mul_totalDegree` |
| 正权重颜色的总度数 | `Palette.totalDegree_eq_mul_lagrangian` |
| 原稿平均条件度数等式 | `Palette.average_conditionalDegree_eq_lagrangian` |
| rainbow 条件度数界 | `Palette.conditionalDegree_le_one_sub_weight_pow` |
| 最优颜色权重的约束 | `Palette.lagrangian_le_one_sub_weight_pow` |

## 4. 把三项准备工作接在一起

`Palette.exists_pairCovered_rainbow_approx` 合并前述结果。给定

\[
0\le a<\lambda(P),
\]

它产生正整数 \(L\)、非空集合 \(S\subseteq V\times[L]\)，以及

\[
Q=P^{[L]}[S]\longrightarrow P
\]

的实际同态。\(Q\) 是 rainbow 且 pair-covered，具有每个颜色权重都为正的最优概率权重，并满足

\[
a<\lambda(Q)\le\lambda(P),
\qquad
\sum_sD_s(x)=k\lambda(Q)\quad(x\in V(Q)).
\]

阈值 \(a\ge0\) 用来排除工程中 Lagrangian 约定为零的空颜色集。取 \(a\) 为论文中的正阈值即可直接使用这个接口。输入 palette 的对称性由复制和诱导操作保持；对禁用同态的保持也可沿所给出的实际同态复合。

## 5. 加权 Hall 条件给出实际运输矩阵

`WeightedKernel.exists_transport_of_hall` 处理一般有限关系 \(G\)，不要求行列质量已经归一化。若非负行需求 \(r_x\)、列需求 \(c_y\) 总和相等，并且每个行集合 \(S\) 满足

\[
\sum_{x\in S}r_x\le\sum_{y\in N(S)}c_y,
\]

则存在实际矩阵 \(T\)，满足

\[
T_{xy}\ge0,\qquad T_{xy}=0\text{ if }(x,y)\notin G,
\]

\[
\sum_yT_{xy}=r_x,\qquad\sum_xT_{xy}=c_y.
\]

证明先由 Hall 条件推出势函数的对偶不等式。对非负势函数，逐次减去正支撑上的最小值；每次至少删去一个正坐标，因而可按支撑大小归纳。任意实值势函数通过共同平移化为这一情形，总需求相等保证平移项抵消。

然后取所有允许边的关联向量的有限凸包。它是闭凸集。如果归一化的需求向量不在其中，分离定理给出一组违反上述对偶不等式的势函数。于是需求向量在凸包内；提取凸组合系数并乘回总需求，就得到 \(T\) 的每一个矩阵元。总需求为零时直接取零矩阵。这项证明也覆盖空底集。

相关模块为 `Weighted/TransportDual.lean` 和 `Weighted/FiniteTransport.lean`。

## 6. 稠密关系上的混合核

`WeightedKernel` 用有限实数和定义加权均值、平方范数以及核的作用：

\[
\|f\|_\mu^2=\sum_x\mu(x)f(x)^2,
\qquad
(Kf)(x)=\sum_y\mu(y)K(x,y)f(y).
\]

`MeanZeroBound μ K ρ` 表示每个零均值函数都满足

\[
\|Kf\|_\mu^2\le\rho^2\|f\|_\mu^2.
\]

设 \(\mu\) 是有限正概率权重，\(G\) 每行、每列的缺失质量至多为 \(\varepsilon\)，且 \(0<\varepsilon\le1/3\)。`WeightedKernel.exists_mixingKernel` 给出非负核 \(K\)，支持在 \(G\) 上，行列积分都等于一，并满足零均值界 \(3\varepsilon\)。

证明完整实现原稿的补足过程。令 \(B=1-1_G\)，\(a,b\) 是 \((1-\varepsilon)1_G\) 的行列缺额。它们落在 \([\varepsilon,2\varepsilon]\) 内，且总质量相同。大质量行集合接触所有列；小质量行集合的需求至多为 \(2\varepsilon^2\)，邻域可供给至少 \(\varepsilon(1-\varepsilon)\)。因此加权 Hall 条件成立，上一节给出运输矩阵 \(T\)。

再定义

\[
A(x,y)=\frac{T_{xy}}{\mu(x)\mu(y)},
\qquad K=(1-\varepsilon)1_G+A.
\]

加权 Schur 估计分别给出 \(B\) 的界 \(\varepsilon\) 和 \(A\) 的界 \(2\varepsilon\)。零均值时 \(Kf=-(1-\varepsilon)Bf+Af\)，从而得到原稿的 \(3\varepsilon\) 常数。形式化证明使用平方范数，最终常数为 \(9\varepsilon^2\)。

若 \(G\) 对称，先将运输矩阵与其转置平均，得到对称的 \(K\)。`exists_selfAdjoint_mixingKernel` 进一步明确给出

\[
\langle f,Kg\rangle_\mu=\langle g,Kf\rangle_\mu.
\]

对称版本只需缺失行质量的假设；列条件由对称性推出。

| 结论 | Lean 声明 |
|---|---|
| 加权 Schur 界 | `WeightedKernel.schur_bound` |
| 稠密关系的加权 Hall 条件 | `WeightedKernel.dense_deficit_hall` |
| Hall 条件的对偶不等式 | `WeightedKernel.hall_dual_nonneg` |
| 实际运输矩阵存在性 | `WeightedKernel.exists_transport_of_hall` |
| 原稿混合核引理 | `WeightedKernel.exists_mixingKernel` |
| 对称版本 | `WeightedKernel.exists_symmetric_mixingKernel` |
| 明确的自伴随配对等式 | `WeightedKernel.exists_selfAdjoint_mixingKernel` |

最终混合核定理已经通过所证明的 Hall 运输定理消去了运输存在性的前提。带 `_of_transport` 后缀的模块保留为可复用的中间接口。

## 7. 独立集与交叉独立集

设双随机核 \(K\) 的零均值界为 \(\rho\)。若 \(K\) 在 \(A\times B\) 上为零，记 \(a=\mu(A)\)、\(b=\mu(B)\)。将两个示性函数中心化后，配对值恰为 \(-ab\)。加权 Cauchy–Schwarz 不等式给出

\[
(ab)^2\le\rho^2a(1-a)b(1-b).
\]

若 \(a>0\)，于是

\[
\mu(B)\le\frac{\rho^2}{\mu(A)}.
\]

令 \(A=B\)，当 \(\rho\ge0\) 时得到

\[
\mu(A)\le\frac{\rho}{1+\rho}.
\]

这些分别是 `WeightedKernel.cross_mass_sq_le`、`cross_mass_le` 和 `independent_mass_le`。它们直接对有限集合和实际核作用求和。这里不需要 \(\rho<1\)；原稿使用的参数范围是其特例。

## 8. 任意有限乘积保持相同的界

对有限指标集 \(I\) 和各自的有限颜色集 \(X_i\)，工程直接定义

\[
\mu(x)=\prod_{i\in I}\mu_i(x_i),
\qquad
K(x,y)=\prod_{i\in I}K_i(x_i,y_i).
\]

这些分别是 `WeightedKernel.piWeight` 和 `piKernel`；不同坐标可以使用不同的颜色类型。证明先检查乘积权重归一化、核非负以及每行每列的积分为一，再证明

\[
\forall i,\ \|K_i\|_{L^2_0(\mu_i)}\le\rho
\quad\Longrightarrow\quad
\|K\|_{L^2_0(\mu)}\le\rho.
\]

二因子情形把函数写成行均值与行中心化余项之和。两部分正交，核作用后也保持正交；一部分使用第一个因子的零均值界，另一部分使用第二个因子的零均值界和第一个随机核在全空间上的收缩性。因此平方范数中的共同系数始终为 \(\rho^2\)。

一般情形按指标集大小归纳，通过实际的类型等价将乘积分成一个坐标和其余坐标。权重、核作用、均值和平方范数都沿此等价搬运。这个过程得到 `WeightedKernel.meanZeroBound_pi`，无须将乘积的算子界另设为前提。空指标集也包含在内：乘积空间为单点，零均值函数只能为零。

将上一节的协方差估计应用于这些实际的乘积权重和乘积核，得到

\[
\mu(B)\le\frac{\rho^2}{\mu(A)},
\qquad
\mu(A)\le\frac{\rho}{1+\rho}.
\]

常数不依赖因子数量，完整覆盖原稿 `fu-lem:cross` 的乘积部分。核支持也保持：若每个 \(K_i\) 支持在 \(G_i\) 上，则乘积核支持在逐坐标关系 \(\bigwedge_i G_i\) 上。所以对这些关系的独立集，可直接使用上述核估计。

| 结论 | Lean 声明 |
|---|---|
| 实际的二因子范数估计 | `WeightedKernel.meanZeroBound_prod` |
| 沿类型等价搬运算子界 | `WeightedKernel.MeanZeroBound.comap` |
| 任意有限乘积的概率权重 | `WeightedKernel.isProbabilityWeight_pi` |
| 任意有限乘积的双随机核 | `WeightedKernel.DoublyStochastic.pi` |
| 任意有限乘积保持共同零均值界 | `WeightedKernel.meanZeroBound_pi` |
| 逐坐标关系上的支持 | `WeightedKernel.piKernel_supported` |
| 乘积中的交叉独立集 | `WeightedKernel.cross_mass_le_pi` |
| 乘积中的独立集 | `WeightedKernel.independent_mass_le_pi` |

这些结果要求每个因子的概率权重非负、归一化，核非负且双随机。权重无需严格为正，算子界的归纳也无需 \(\rho<1\)；独立集的最终分式界使用 \(\rho\ge0\)。

## 9. 重坐标截面和精确团边缘分布

第五阶段完成原稿 `fu-lem:heavy-section` 和 `fu-lem:exact-marginals`，完整证明链见 `HEAVY-SECTIONS-CLIQUES.zh-CN.md`。

对前述非负双随机核的实际乘积中的独立集 \(F\)，记 \(\alpha=\mu(F)\)。若各因子的共同零均值界为 \(\rho>0\)，且 \(\alpha\ge24\rho^2\)，则存在坐标 \(i\) 和颜色 \(a\)，使该坐标截面的质量至少为

\[
\frac14\left(\frac{\alpha}{\rho}\right)^{3/2}.
\]

证明把示性函数分成常数、单坐标中心化函数之和 \(g\)，以及正交余项。实际乘积核在余项上满足平方范数界 \(\rho^4\)。令 \(W=\mathbb E g^2\)，独立性给出 \(\alpha^2\le\rho W+\rho^2\alpha\)；再结合已证四阶矩界 \(\mathbb E g^4\le M^2W+3W^2\) 和示性函数的 Hölder 形式，得到上述精确常数。这里的 \(M\) 是实际坐标截面质量的最大值。坐标平均通过固定坐标后求和定义，因而零权重颜色也包含在内。

对 rainbow palette \(P\) 及其概率权重 \(\mu\)，若每个正权重颜色满足平均条件度数至少为 \(1-\delta\)，且

\[
2\le k\le u,\qquad k!\,u\binom uk\delta<1,
\]

则存在实际的有序完全对称 rainbow \(u\)-团概率分布，每个位置的颜色边缘分布都恰好为 \(\mu\)。证明先用单射计数得到严格超过 \(1-1/u\) 的固定颜色成团概率，再通过经验分布的有限凸包和循环移位平均构造精确边缘。最优权重版本直接使用驻点等式，取 \(\delta=1-\lambda(P)\)。

| 结论 | Lean 声明 |
|---|---|
| 实际单坐标投影及正交分解 | `WeightedKernel.coordinateMean`、`WeightedKernel.normSq_firstLevel_decomposition` |
| 高阶余项的平方范数界 | `WeightedKernel.higherLevel_bound` |
| 独立集的谱不等式 | `WeightedKernel.independent_spectral_lower_bound` |
| 独立坐标和的四阶矩及示性函数 Hölder | `WeightedKernel.fourthMoment_coordinateSum_le`、`WeightedKernel.indicator_holder_fourth` |
| 原稿重坐标截面引理 | `WeightedKernel.exists_heavy_coordinate_section` |
| 固定颜色后的精确成团概率界 | `Palette.fixedSuccess_completeTuples_ge`、`Palette.fixedSuccess_completeTuples_gt` |
| 经验分布凸包与实际精确边缘 | `WeightedKernel.mem_convexHull_tupleEmpirical`、`WeightedKernel.exists_exact_marginals` |
| 原稿精确团边缘引理及最优权重版本 | `Palette.exists_exact_clique_marginals`、`Palette.exists_exact_clique_marginals_of_optimal` |

## 10. 最优权重矩与小颜色集的质量

第六阶段完成原稿 `fu-lem:moments`。沿用原稿的常数

\[
c=\binom{k}{2},\qquad
A=3k\left(\binom{k}{3}+\binom{k}{4}\right)+1,\qquad
\gamma=1-\frac cq+\frac A{q^2}.
\]

若 \(k\ge3\)、\(q\ge2c\)、\(q\ge2A\)，且有限 rainbow palette \(P\) 的最优概率权重 \(\mu\) 满足 \(\lambda(P)>\gamma\)，则

\[
\mu(x)<\frac{k}{q}\quad\text{对所有颜色 }x,
\qquad
\sum_x\mu(x)^2<\frac1q.
\]

第 3 节的驻点界与有限等比和给出第一项。第二项使用实际独立采样的碰撞事件：一对位置相等的概率为 \(\sum_x\mu(x)^2\)；两对位置共享一个位置时，交概率为 \(\sum_x\mu(x)^3\)；四个位置互异时，交概率为 \((\sum_x\mu(x)^2)^2\)。有限求和直接证明这三项恒等式，零权重颜色也包含在内。

两项 Bonferroni 不等式对有序的不同事件对求和，交事件项前乘以 \(1/2\)。递增位置对的计数给出

\[
\Lambda_P(\mu)\le
1-c\sum_x\mu(x)^2
+3\binom{k}{3}\sum_x\mu(x)^3
+3\binom{k}{4}\left(\sum_x\mu(x)^2\right)^2.
\]

这个碰撞上界适用于任意概率权重。把最优权重的第一项界代入，再用 \(A\) 中的 \(+1\)，便得到严格的二阶矩界。

若 \(S\) 是至多含 \(n\) 个颜色的有限集，逐点权重界和有限 Cauchy–Schwarz 进一步给出

\[
\sum_{x\in S}\mu(x)\le
\min\left\{\frac{kn}{q},\sqrt{\frac nq}\right\}.
\]

该形式包含空集，第七阶段已将它接入坐标预算。完整证明链见 `OPTIMAL-MOMENTS.zh-CN.md`。

| 结论 | Lean 声明 |
|---|---|
| 原稿常数 \(A,\gamma\) | `MomentBounds.correction`、`MomentBounds.threshold` |
| 最大最优颜色权重 | `Palette.optimal_weight_lt_div` |
| 实际碰撞与交事件概率 | `Palette.pairEqualityMass_eq`、`Palette.pairEqualityIntersectionMass_shared`、`Palette.pairEqualityIntersectionMass_disjoint` |
| 有限非负权重的两项 Bonferroni | `WeightedKernel.twoTerm_bonferroni` |
| 固定位置对的交概率之和 | `Palette.pair_intersection_sum_le` |
| 任意概率权重的碰撞矩上界 | `Palette.weightedValue_le_collision_moments` |
| 原稿最优权重矩引理及自然数参数版本 | `Palette.optimal_weight_moment_bounds`、`Palette.optimal_weight_moment_bounds_nat` |
| 小颜色集的线性、平方及最小值界 | `Palette.optimal_subset_weight_bounds`、`Palette.optimal_subset_weight_le_min` |

## 11. 坐标预算与最优权重的应用

第七阶段完成原稿 `fu-lem:budget`。对任意有限指标集和实数 \(b\ge1\)，若

\[
x_i\ge0,\qquad \sum_i x_i\le1,\qquad
0\le s_i\le\min\{b x_i,\sqrt{x_i}\},\qquad
\prod_i(1-s_i)\le\kappa<2^{-8b^2},
\]

则存在实际坐标 \(j\) 满足 \(x_j\ge1-4\kappa\)。这里的幂是实数幂，常数与原稿相同。`CoordinateBudget.exists_heavy_coordinate_of_min` 给出这一完整接口；`exists_heavy_coordinate` 分别接收线性界和平方根界。

证明先在所有 \(x_i\le1-1/(2b)\) 的反设下得到 \(1-s_i\ge1/(4b)>0\)，然后对数求和给出乘积至少为 \(e^{-4b^2}\ge2^{-8b^2}\)。这与严格阈值矛盾。选出重坐标后，其他坐标的总切片质量小于 \(1/2\)，有限乘积界给出 \(\prod_i(1-s_i)\ge(1-x_j)/4\)。空指标集的前提矛盾；\(\kappa=0\) 和 \(s_i=1\) 包含在同一结论中。

应用到各坐标的最优 palette 权重时，令 \(S_i\) 是定义切片的不同颜色组成的集合，\(n_i\) 是分配到该坐标的根数，只要求 \(|S_i|\le n_i\)。不同根可以使用同一个颜色；其颜色质量在 \(s_i=\sum_{a\in S_i}\mu_i(a)\) 中计算一次，根数仍分别计入 \(n_i\)。取 \(b=k\)、\(x_i=n_i/q\)，便得到

\[
\sum_i n_i\le q,\qquad \prod_i(1-s_i)\le\kappa<2^{-8k^2}
\quad\Longrightarrow\quad
\exists j:\ n_j\ge(1-4\kappa)q.
\]

`Palette.exists_coordinate_with_large_optimal_budget` 接收实数 \(q\)，`exists_coordinate_with_large_optimal_budget_nat` 给出自然数预算版本。它们直接调用第 10 节的最优权重矩估计，允许零权重颜色及不同坐标使用不同的有限颜色类型。坐标切片并的补集由每个坐标同时避开 \(S_i\) 的点组成，其乘积质量为 \(\prod_i(1-s_i)\)，所以覆盖率至少为 \(1-\kappa\) 给出所需的乘积上界。

本阶段的完整假设、证明和接口见 [COORDINATE-BUDGET.zh-CN.md](COORDINATE-BUDGET.zh-CN.md)。

## 12. 已接入乘积选择命题

第八阶段的 `Palette.exists_rootClass_factor_of_product_hom` 已从原稿条件证明：若 \(\prod_iE_i\) 映入根类成员，则某个完整因子 \(P_j\) 属于根类。兼容关系的缺失质量由驻点等式控制，根纤维独立性把混合核接入重截面，切片覆盖把根分配接入坐标预算，最后通过避开全部坏线的完整 profiles 得到删除至多 \(q\) 个源颜色的结论。概率计算在正支撑上进行，坏线和最终删除保留零权重颜色。具体接口见 [PRODUCT-SELECTOR.zh-CN.md](PRODUCT-SELECTOR.zh-CN.md)。

后续还需完成有限类型目录与守卫构造，并连接普通 Turán 密度与相应 Lagrangian 上确界的接口。已经完成的根类容量、有界诱导障碍和直接余度分支继续保留。
