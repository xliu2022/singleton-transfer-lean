# 乘积选择命题：证明地图

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

本页对应原稿的乘积选择命题 `fu-prop:selector`。它把混合核、精确团边缘分布、矩估计和坐标预算接到实际的根纤维上，最后从一个乘积同态中选出属于根删除类的源因子。

以下 Lean 名称均位于 `SingletonTransfer` 命名空间。

## 1. 命题说什么

固定非空禁用族 \(\mathcal A\)，其中每个成员都是 rainbow \(k\)-ary palette，颜色数至多为 \(h\)。设 \(k\ge3\)、\(h\ge k\)，并采用下节的参数。若各个 \(P_i\) 都是有限 rainbow palettes，且

\[
\lambda(P_i)>\gamma=1-\frac cq+\frac A{q^2},
\]

各个 \(E_i\supseteq P_i\) 能用允许元组覆盖 \(P_i\) 的每一对不同颜色，那么

\[
\varphi:\prod_i E_i\longrightarrow T,
\qquad T\in\mathscr C_q
\quad\Longrightarrow\quad
\exists j,\ P_j\in\mathscr C_q.
\]

参数只依赖 \(k,h\)，与因子数无关。

这里 \(T\in\mathscr C_q\) 表示存在根集合 \(R\)，使 \(|R|\le q\)、允许元组不重复任何根颜色，并且 \(T-R\) 接收不到 \(\mathcal A\) 中任何成员的同态。对 rainbow 源 palette，根类结论就是：删去至多 \(q\) 个颜色后，剩余诱导 palette 是 deficient 的。

形式化允许 \(P_i\) 与 \(E_i\) 使用不同颜色类型，以同态 \(f_i:P_i\to E_i\) 代替包含关系。`CoversPairs (E i) (f i)` 要求每对不同的源颜色能在某个允许元组的两个不同位置出现。\(f_i\) 不需要单射；原稿的包含情形取自然 inclusion 即可。

总入口是 [ProductSelector.lean](../SingletonTransfer/Theorems/ProductSelector.lean) 中的 `Palette.exists_rootClass_factor_of_product_hom`。它直接接受原稿的密度、配对覆盖、\(q\ge Q(k,h)\) 和目标根类假设，结论为 `∃ j, RootClass A q (P j)`。因子指标使用任意有限类型；禁用族索引只需非空，各成员颜色集有限且满足统一的 \(h\) 上界。

## 2. 参数与原稿一致

令

\[
\begin{aligned}
c&=\binom k2,&
A&=3k\left(\binom k3+\binom k4\right)+1,&
K&=3k(k-1)c,\\
\eta&=\min\left\{2^{-8k^2-4},\frac1{16(1+12K)}\right\},&
m_0&=\frac{\eta^2}{16K^2},&
t&=\left\lceil\frac h\eta\right\rceil,\\
a_0&=A+c+2,&
\rho&=\frac Kq,&
\gamma&=1-\frac cq+\frac A{q^2}.
\end{aligned}
\]

原稿的十项下界全部保留：

\[
Q(k,h)=\left\lceil\max\left\{
2c,\ 2A,\ (k-1)(k-2)+1,\ K,
\frac{24K^2}{\eta},\ \frac{16K^4}{\eta^3},
2ct^{k+1},\ 2ca_0^2,\ 2a_0^k,\ 2a_0
\right\}\right\rceil.
\]

[SelectorParameters.lean](../SingletonTransfer/Weighted/SelectorParameters.lean) 定义这些量，并从单一假设 `SelectorParameters.Q k h ≤ q` 推导各处所需的不等式。\(A\) 复用 `MomentBounds.correction`，\(\gamma\) 复用 `MomentBounds.threshold`；\(t\) 和 \(Q\) 采用自然数向上取整。

| 原稿中使用的估计 | 参数接口 |
|---|---|
| 恢复 \(Q\) 中的十项下界 | `SelectorParameters.bounds` |
| 兼容关系缺失行质量至多 \(K/(3q)\) | `SelectorParameters.kernel_deficit_le` |
| \(k!t\binom tk(1-\lambda(P_i))<1/2\) | `SelectorParameters.clique_failure_lt_half` |
| \(2h\le t\)，且 \((h-1)/t<\eta\) | `SelectorParameters.two_mul_h_le_t`、`outside_mass_lt_eta` |
| \(24\rho^2\le\eta/q\)，重截面质量至少 \(m_0\) | `SelectorParameters.heavy_condition`、`heavy_section_lower` |
| \(q\rho^2/m_0\le\eta\) | `SelectorParameters.q_mul_error_le_eta` |
| \(3\eta<2^{-8k^2}\)，\(\eta(1+12q\rho)\le1/16\) | `SelectorParameters.three_eta_lt_budget`、`eta_mul_q_rho_le` |

## 3. 从最优权重到实际乘积概率空间

为每个 \(P_i\) 选择最优概率权重 \(\mu_i\)，令 \(X_i\) 为其正支撑。支撑上的限制仍是概率权重，诱导 palette 保持原 Lagrangian。因此矩估计与密度条件都能在 \(X_i\) 上使用。

兼容关系要求两个颜色能在每一对指定的不同位置完成为 \(E_i\) 的允许元组。最优权重的条件度等式给出缺失行质量上界，再由有限运输构造得到支撑于此关系的双随机核，均值零范数界为 \(\rho\)。对应接口为 `Palette.exists_compatibilityKernel_on_support`，见 [CompatibilityKernel.lean](../SingletonTransfer/Theorems/CompatibilityKernel.lean)。

精确团边缘分布定理给出长度为 \(t\) 的完整元组分布：每个位置的边缘分布都是 \(\mu_i\)，非零权重元组在该坐标 palette 中完整。各坐标的分布取实际有限乘积，再对齐位置，便得到每个对齐点的分布都是 \(\mu=\bigotimes_i\mu_i\)。这一步由有限乘积求和证明，接口是 `WeightedKernel.aligned_marginal` 和 `mean_card_alignedPositions`，见 [AlignedSampling.lean](../SingletonTransfer/Weighted/AlignedSampling.lean)。

## 4. 数据质量小，重根纤维几乎落在坐标切片上

取目标根集合 \(R\)，令 \(D\) 为映到 \(R\) 外的乘积点。任一完整对齐元组在 \(D\) 中至多有 \(h-1\) 个位置：否则将一个禁用成员的全部颜色分配到不同位置，会得到它到 \(T-R\) 的同态。因此

\[
\mu(D)\le\frac{h-1}{t}<\eta.
\]

`Palette.data_mass_le_of_complete_marginals` 将实际完整元组、禁止同态和期望计数合并为这个质量上界，见 [SelectorSampling.lean](../SingletonTransfer/Theorems/SelectorSampling.lean)。

对每个根 \(z\)，其纤维 \(F_z\) 在乘积核下独立。若 \(\mu(F_z)>\eta/q\)，重截面定理给出一个坐标切片，其截面质量至少为 \(m_0\)。配对覆盖使其与其他颜色的截面交叉独立，所以纤维在该切片外的质量至多

\[
e=\frac{\rho^2}{m_0}.
\]

`WeightedKernel.exists_heavy_slice_assignment` 实际构造每个根的分配：未分配的根纤维质量至多 \(\eta/q\)，已分配的根给出一个坐标和颜色，并满足上述离片估计。

令 \(S_i\) 为分配到坐标 \(i\) 的不同切片颜色，\(n_i\) 为分配到该坐标的根数。`assignedColors` 与 `assignedRoots` 分别保存这两个有限集合，并证明

\[
|S_i|\le n_i,\qquad \sum_i n_i\le q.
\]

实际纤维覆盖给出

\[
\mu\left(\bigcup_i\{x:x_i\in S_i\}\right)\ge1-\kappa,
\qquad
\kappa=\mu(D)+\eta+qe<3\eta.
\]

对应 `coordinateSliceUnion_mass_ge_of_assignment_budget`，见 [SliceAssignments.lean](../SingletonTransfer/Weighted/SliceAssignments.lean)。重复使用同一切片颜色的不同根在 \(n_i\) 中分别计数。

## 5. 坐标预算集中，坏线总质量小

最优权重矩估计给出

\[
s_i:=\mu_i(S_i)
\le\min\left\{\frac{kn_i}{q},\sqrt{\frac{n_i}{q}}\right\}.
\]

切片覆盖公式将上一节的覆盖率变成 \(\prod_i(1-s_i)\le\kappa\)。坐标预算引理于是选出 \(j\)，使

\[
n_j\ge(1-4\kappa)q.
\]

接口为 `Palette.exists_coordinate_with_large_optimal_budget_of_slice_coverage`，见 [OptimalCoordinateBudget.lean](../SingletonTransfer/Theorems/OptimalCoordinateBudget.lean)。

固定这个坐标。根 \(z\) 的坏线集合由那些余下坐标的点组成：沿 \(P_j\) 的全部颜色变化时，\(z\) 至少出现两次。坏线集合独立；若 \(z\) 分配到 \(j\)，它又与相应重截面交叉独立。因此已分配到 \(j\) 的根贡献至多 \(e\)，其他根贡献至多 \(\rho\)。有限集合求和给出

\[
\mu_{-j}\left(\bigcup_z Z_j(z)\right)
\le qe+4\kappa q\rho
<\eta(1+12K)\le\frac1{16}.
\]

纤维与坏线的几何性质见 [SelectorFibers.lean](../SingletonTransfer/Theorems/SelectorFibers.lean)，求和接口为 `WeightedKernel.mass_biUnion_le_of_large_part`。

## 6. 从好 profiles 回到完整的源 palette

在除 \(j\) 外的坐标独立抽取完整元组。因为 \(t\ge2h\) 且坏线并集质量很小，期望计数保证某个非零权重样本含有至少 \(h\) 个好位置。`Palette.exists_complete_profiles_avoiding` 选出这些 profiles，每个坐标行仍是完整元组。

对 \(P_j\) 的每个颜色 \(x\)，收集它在这些 profiles 上遇到的目标根。不同源颜色得到的根集合不交：同一 profile 使用好线条件，不同 profiles 使用配对覆盖和其他坐标中的完整元组。给每个非空根集合选一个代表，可知至多 \(q\) 个源颜色遇到根。

删去这些颜色。若剩余 palette 接收某个禁用成员的同态，就将该成员的至多 \(h\) 个颜色单射地放到不同 profiles 上。由于禁用成员 rainbow，每个允许元组使用不同位置，于是得到它到 \(T-R\) 的同态，与 deficiency 矛盾。这证明 \(P_j\in\mathscr C_q\)。最后一步由 `Palette.rootClass_of_clique_profiles` 完成，见 [SelectorProfiles.lean](../SingletonTransfer/Theorems/SelectorProfiles.lean)。

## 7. 正支撑与全部颜色各自在哪里使用

概率分布与混合核在正支撑 \(X_i\) 上构造；原 palette \(P_i\) 的全部颜色保留在配对覆盖、坏线定义和最终删根结论中。因此零权重颜色也受根分离论证控制，结论针对完整的 \(P_j\)。[WeightedSelector.lean](../SingletonTransfer/Theorems/WeightedSelector.lean) 的 `Palette.exists_rootClass_factor_of_weighted_data` 显式区分这两层颜色空间，并组合上述证明链。

单因子情形另有直接接口 `Palette.rootClass_of_pair_covered_hom`：配对覆盖阻止两个源颜色映到同一目标根，拉回根集合后即可得到结论。一般乘积证明也允许选出坐标后的余下坐标集为空；此时空积空间只有一个点，乘积权重为一，profile 的坐标完整性条件为空真。

## 8. 与全文主定理的衔接

本命题完成从乘积同态到单个根类因子的选择步骤。下一段需要把它用于有限障碍目录和守卫构造，再连接普通 Turán 密度与同态禁类 Lagrangian 上确界的接口。已有的有界诱导障碍结论为目录构造提供大小界；完整的 ordinary 转移定理还需这些后续步骤。
