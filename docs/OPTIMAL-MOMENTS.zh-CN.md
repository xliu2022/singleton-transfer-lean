# 最优权重的矩估计

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

第六阶段完成原稿 `fu-lem:moments`。这一引理把 palette 的高 Lagrangian 转成对最优颜色权重的两项限制；第七阶段已将它们接入完整的坐标预算引理。所有 Lean 名称位于 `SingletonTransfer` 命名空间。

## 1. 完整结论与参数

沿用原稿记号

\[
c=\binom{k}{2},\qquad
A=3k\left(\binom{k}{3}+\binom{k}{4}\right)+1,
\qquad
\gamma=1-\frac cq+\frac A{q^2}.
\]

设 \(k\ge3\)，\(q\ge2c\) 且 \(q\ge2A\)。若 \(P\) 是有限 rainbow palette，\(\mu\) 是其最优概率权重，且 \(\lambda(P)>\gamma\)，则

\[
\mu(x)<\frac{k}{q}\quad\text{对每个颜色 }x,
\qquad
\sum_x\mu(x)^2<\frac1q.
\]

最终入口是 `Palette.optimal_weight_moment_bounds`。其参数 \(q\) 可以是实数；`optimal_weight_moment_bounds_nat` 给出自然数 \(q\) 的版本，假设直接采用原稿中的整数表达式。

原稿的全局参数条件还包含其他下界。这里仅用到 \(q\ge2c,2A\)，所以该定理直接覆盖原稿所需范围。零权重颜色包含在结论中。

`MomentBounds.correction` 和 `MomentBounds.threshold` 分别表示原稿的 \(A\) 和 \(\gamma\)。

## 2. 最大颜色权重

此前的驻点等式与 rainbow 条件已经给出：对正权重颜色，

\[
\lambda(P)\le(1-\mu(x))^{k-1}.
\]

由 \(q\ge2c\) 及 \(A>0\)，有 \(\gamma>1/2\)。令 \(m=\mu(x)>0\)，利用有限等比和

\[
1-(1-m)^{k-1}
=m\sum_{j=0}^{k-2}(1-m)^j
>\frac{(k-1)m}{2}.
\]

原稿用积分证明这一步；形式化使用同一函数的有限等比和，保留相同的严格下界。另一方面，

\[
1-(1-m)^{k-1}\le1-\lambda(P)<\frac cq.
\]

再用 \(2c=k(k-1)\)，得到 \(m<k/q\)。零权重颜色由 \(q>0\) 直接处理。

`MomentBounds.max_weight_numeric` 完成标量推导，`Palette.optimal_weight_lt_div` 将其接到实际 palette 的驻点结论上。

## 3. 三种碰撞概率

独立采样 \(k\) 个颜色，位置 \(i,j\) 的碰撞事件为两处颜色相同。代码直接计算有限乘积权重下的事件质量：

| 事件 | 概率 |
|---|---|
| 两个不同位置颜色相同 | \(\sum_x\mu(x)^2\) |
| 两个碰撞事件恰好共享一个位置 | \(\sum_x\mu(x)^3\) |
| 两个碰撞事件使用四个不同位置 | \((\sum_x\mu(x)^2)^2\) |

这些恒等式通过单射限制采样公式，约化为二、三、四个坐标的有限求和。四位置公式允许两对碰撞使用同一个颜色；平方项包含这些样本。

对应文件为 `Palette/CollisionProbabilities.lean`。位置类型可以是任意有限类型。

## 4. 两项 Bonferroni 与原稿系数

`WeightedKernel.twoTerm_bonferroni` 对任意有限非负权重证明两项 Bonferroni 不等式。交事件之和遍历有序的不同事件对，因此其前面恰好乘以 \(1/2\)。该通用结论不要求权重总和为一。

碰撞事件用递增位置对 \((i,j)\)（\(i<j\)）索引，共有 \(c\) 个。固定一个位置对：

- 与它不同且共享位置的事件至多有 \(2(k-2)\) 个；
- 与它没有公共位置的事件恰好有 \(\binom{k-2}{2}\) 个。

`CollisionPairs.adjacent_card_le` 将第一类事件包含到两个明确的有限像的并中；`disjointPairs_card` 将第二类事件识别为补集上的递增位置对。随后使用恒等式

\[
c(k-2)=3\binom{k}{3},\qquad
c\binom{k-2}{2}=6\binom{k}{4}.
\]

记 \(S_\ell=\sum_x\mu(x)^\ell\)。结合实际碰撞概率及 Bonferroni 的 \(1/2\)，得到至少一个碰撞的概率下界

\[
cS_2-3\binom{k}{3}S_3-3\binom{k}{4}S_2^2.
\]

rainbow palette 的允许元组与碰撞事件不相交。因而

\[
\Lambda_P(\mu)
\le1-cS_2+3\binom{k}{3}S_3+3\binom{k}{4}S_2^2.
\]

这就是 `Palette.weightedValue_le_collision_moments`。它适用于任意概率权重，甚至不需要最优性或 \(k\ge3\)。最终矩引理再使用最优性，把 \(\Lambda_P(\mu)\) 换成 \(\lambda(P)\)。

## 5. 从碰撞上界得到二阶矩

最大颜色权重的结论给出

\[
S_2\le\frac{k}{q},\qquad S_3\le\frac{k}{q}S_2.
\]

代入碰撞上界，得到

\[
\lambda(P)\le1-\left(c-\frac{A-1}{q}\right)S_2.
\]

\(q\ge2A\) 保证括号内系数为正。若 \(S_2\ge1/q\)，则

\[
\lambda(P)\le1-\frac cq+\frac{A-1}{q^2}
=\gamma-\frac1{q^2}<\gamma,
\]

与假设矛盾。`MomentBounds.second_moment_numeric` 完成这段推导，包括系数正性及最后的严格差值。

## 6. 给坐标预算使用的子集界

若颜色集合 \(S\) 至多有 \(n\) 个元素，令 \(s=\sum_{x\in S}\mu(x)\)。最终定理进一步给出

\[
s\le\frac{kn}{q},\qquad s^2\le\frac nq,
\qquad
s\le\min\left\{\frac{kn}{q},\sqrt{\frac nq}\right\}.
\]

线性界来自每个颜色的权重界；平方界来自有限 Cauchy–Schwarz 以及全体颜色的二阶矩界。空集与 \(n=0\) 包含在同一结论中。

入口为 `Palette.optimal_subset_weight_bounds` 和 `Palette.optimal_subset_weight_le_min`。第七阶段通过这一形式，把分配给各坐标的根数转成了切片质量预算，见第 8 节。

## 7. 主要 Lean 入口

| 内容 | 声明 |
|---|---|
| 原稿参数 \(A,\gamma\) | `MomentBounds.correction`、`MomentBounds.threshold` |
| 最大最优颜色权重 | `Palette.optimal_weight_lt_div` |
| 通用有限 Bonferroni | `WeightedKernel.twoTerm_bonferroni` |
| 实际碰撞概率 | `Palette.pairEqualityMass_eq`、`pairEqualityIntersectionMass_shared`、`pairEqualityIntersectionMass_disjoint` |
| 固定事件的交概率之和 | `Palette.pair_intersection_sum_le` |
| 碰撞矩上界 | `Palette.weightedValue_le_collision_moments` |
| 完整最优权重矩引理 | `Palette.optimal_weight_moment_bounds`、`optimal_weight_moment_bounds_nat` |
| 任意小颜色集的质量界 | `Palette.optimal_subset_weight_bounds`、`optimal_subset_weight_le_min` |

## 8. 已接入坐标预算

第七阶段完成原稿 `fu-lem:budget`：从各坐标的上述质量预算与乘积 \(\prod_i(1-s_i)\) 很小，推出某个坐标承载了接近全部的预算。

`CoordinateBudget.exists_heavy_coordinate_of_min` 的完整结论为：对任意有限指标集和实数 \(b\ge1\)，若 \(x_i\ge0\)、\(\sum_i x_i\le1\)，且

\[
0\le s_i\le\min\{b x_i,\sqrt{x_i}\},\qquad
\prod_i(1-s_i)\le\kappa<2^{-8b^2},
\]

则存在 \(j\) 满足 \(x_j\ge1-4\kappa\)。这里的 \(2^{-8b^2}\) 使用实数幂，常数保持原稿的取值。

已形式化的证明分成两段：先在所有 \(x_i\le1-1/(2b)\) 的反设下，证明 \(1-s_i\ge1/(4b)>0\)，再用对数得到乘积至少为 \(e^{-4b^2}\ge2^{-8b^2}\)，与严格阈值矛盾；选出重坐标后，在其他坐标上使用有限乘积下界 \(\prod(1-s_i)\ge1-\sum s_i\)，得到总乘积至少为 \((1-x_j)/4\)。对数只在第一段使用。空指标集的前提本身矛盾，\(\kappa=0\) 和 \(s_i=1\) 由第二段的非严格不等式统一处理。

应用时取 \(b=k\)、\(x_i=n_i/q\)。这里 \(n_i\) 计算分配到坐标 \(i\) 的根数，\(S_i\) 收集不同的切片颜色，只要求 \(|S_i|\le n_i\)。多个根可以使用同一颜色；其质量在 \(s_i=\sum_{a\in S_i}\mu_i(a)\) 中只计算一次。本篇第 6 节的子集界恰好给出对 \(s_i\) 的两项约束，进而推出某个 \(j\) 满足 \(n_j\ge(1-4\kappa)q\)。

最终入口为 `Palette.exists_coordinate_with_large_optimal_budget` 及其自然数参数版本 `exists_coordinate_with_large_optimal_budget_nat`。前者允许实数 \(q\)，后者采用原稿的整数预算；两个版本都允许零权重颜色和不同坐标具有不同的有限颜色类型。完整证明与接口见 [COORDINATE-BUDGET.zh-CN.md](COORDINATE-BUDGET.zh-CN.md)。

## 9. 后续工作

第八阶段已经将这些结果接成完整的乘积选择命题 `fu-prop:selector`。本篇的矩估计为实际根分配提供切片质量界；坐标预算随后选出承担几乎全部根的坐标，再由坏线与 profiles 论证恢复完整因子的根类性质。原稿的 \(Q(k,h)\) 和全部系数保持不变，详见 [PRODUCT-SELECTOR.zh-CN.md](PRODUCT-SELECTOR.zh-CN.md)。后续仍需完成有限目录、守卫构造与 ordinary 密度接口。本轮增量编译、公理依赖及所有审计目标的空内核重放记录见 `verification` 目录。
