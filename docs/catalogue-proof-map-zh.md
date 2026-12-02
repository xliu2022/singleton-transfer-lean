# 有限目录、守卫与乘积障碍：证明地图

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

本页对应原稿 `fu-sec:catalogue`。本阶段接通 `fu-eq:guard-gap`、经验采样、有限目录、配对守卫和 `fu-eq:product-obstruction`，并把 ordinary 乘积封装为实际简单 \(k\)-graph。

以下 Lean 名称均位于 `SingletonTransfer` 命名空间。

## 1. 本阶段要构造什么

记 \(\beta\) 为相应根类的容量。目标是构造一个有限非空家族 \((E_i)_i\)，每个成员包含一个源 palette \(P_i\)，满足

\[
P_i\notin\mathscr C_q,\qquad \lambda(P_i)>\gamma,
\]

并且 \(E_i\) 覆盖 \(P_i\) 的每一对不同颜色。还需要保证：每个值大于 \(\beta\) 的目标 palette 都接收某个 \(E_i\) 的同态。

一般与 ordinary 分支使用各自的容量：

| 分支 | \(\beta\) | 稠密目标 |
|---|---|---|
| 一般 palette | `rootClassCapacity A q` | 任意有限 palette |
| ordinary | `ordinaryRootClassCapacity A q` | 任意有限 symmetric palette |

[CatalogueCapacity.lean](../SingletonTransfer/Theorems/CatalogueCapacity.lean) 用 `GuardedCatalogue.capacity A q ordinary` 统一这两个入口，同时保留 ordinary 分支的对称性条件。

ordinary 接收结论允许目标本身不 rainbow：准备步骤会先构造映入它的 symmetric rainbow palette。原稿的简单超图目标包含在这一更一般的陈述中。

本阶段的有限目录要求禁用族索引有限。各禁用成员有限、rainbow，颜色数至多为 \(h\)，并至少含一个允许元组；禁用族非空。仍使用原稿的 \(k\ge3\)、\(h\ge k\) 和 \(q\ge Q(k,h)\)。这些条件还给出 \(q>0\) 与相应的 \(\beta<1\)。

## 2. 为什么有足够的采样余量

取 \(c=\binom k2\)、\(a_0=A+c+2\)，其中 \(A\)、\(Q(k,h)\) 和 \(\gamma\) 与乘积选择命题相同。令 \(s=1-a_0/q\)，用“不重复根颜色”的碰撞界估计 Bernstein 多项式，可得

\[
\Phi_{q,k}(0)-\gamma
\ge\frac{2ca_0-A-ca_0^2/q-a_0^k/q^{k-2}}{q^2}
>\frac c{q^2}.
\]

参数下界使两个扣除项分别至多为 \(1/2\)，而 \(2ca_0-A-1>c\)。对应接口为 `SelectorParameters.guard_gap_lower_bound` 和 `guard_gap`，见 [GuardGap.lean](../SingletonTransfer/Weighted/GuardGap.lean)。

两种根类容量都至少为 \(\Phi_{q,k}(0)\)。因此 \(\lambda(Q)>\beta\) 时，

\[
\gamma<\lambda(Q)-\frac c{q^2}.
\]

[CatalogueGap.lean](../SingletonTransfer/Theorems/CatalogueGap.lean) 分别证明一般与 ordinary 版本；`GuardedCatalogue.threshold_lt_sub_sample_loss_of_capacity_lt` 给出统一调用。

## 3. 实际经验采样保留整数分母

从 rainbow palette \(Q\) 的最优权重独立抽取 \(m=q^2\) 个颜色。对一个实际样本 \(x:\mathrm{Fin}\,m\to V(Q)\)，定义

\[
n_v=|\{i:x_i=v\}|,\qquad \widehat\mu(v)=\frac{n_v}{m}.
\]

经验权重的精确期望为

\[
\mathbb E\Lambda_Q(\widehat\mu)
=\frac{(m)_k}{m^k}\lambda(Q)
\ge\lambda(Q)-\frac{\binom k2}{m}
>\gamma.
\]

精确系数来自长度为 \(k\) 的位置单射数 \((m)_k\)；非单射位置映射因 rainbow 条件贡献零。下界使用系数 \(\binom k2\) 的碰撞估计。

于是存在实际样本支撑 \(S\)，满足 \(|S|\le m\)，并有自然数计数 \(n:S\to\mathbb N\)，使

\[
\sum_{v\in S}n_v=m,
\qquad
\gamma<\Lambda_{Q[S]}(n/m).
\]

对应接口为 `Palette.mean_weightedValue_empiricalWeight` 和 `Palette.exists_small_dense_subpalette`，见 [EmpiricalWeights.lean](../SingletonTransfer/Palette/EmpiricalWeights.lean) 与 [SmallDenseSubpalette.lean](../SingletonTransfer/Theorems/SmallDenseSubpalette.lean)。

## 4. 将稠密样本与有界障碍合并

先将稠密目标准备为 pair-covered 的 rainbow palette。统一流程作足够大的 rainbow cloning，再取最小最优支撑。Cloning 保留严格密度余量；诱导支撑保持其 Lagrangian。ordinary 目标具有的对称性在这两步中都保持。

准备后的 palette 仍有值大于对应的 \(\beta\)，所以不属于 \(\mathscr C_q\)。有界诱导障碍定理给出 \(B\)，满足

\[
|B|\le N:=h\sum_{j=0}^{q}h^j,
\qquad Q[B]\notin\mathscr C_q.
\]

将其与上节的样本支撑 \(S\) 合并。诱导 palette \(Q[B\cup S]\) 满足

\[
|B\cup S|\le N+q^2,
\qquad Q[B\cup S]\notin\mathscr C_q,
\]

并保留分母为 \(q^2\)、值大于 \(\gamma\) 的计数权重。样本外颜色取零计数，障碍中的这些颜色仍保留在 palette 中。

`Palette.exists_bounded_dense_induced_obstruction` 实际取并集并证明两项性质；`exists_dense_obstruction_catalogue` 进一步把颜色重新标号为 \(\mathrm{Fin}\,n\)，得到一个目录条目及其到原宿主的单射同态，见 [DenseObstruction.lean](../SingletonTransfer/Theorems/DenseObstruction.lean)。

## 5. 目录成员资格可以有限判定

`Palette.BaseCatalogue` 枚举颜色数至多 \(N+q^2\) 的 palettes，并筛选以下条件：rainbow、不属于根类、具有指定分母的稠密权重；ordinary 分支另要求 symmetric。

密度证书使用有理数：

\[
n:V\to\{0,\ldots,m\},\qquad
\sum_v n_v=m,\qquad
\gamma_{\mathbb Q}<\Lambda_P(n/m).
\]

`MomentBounds.rationalThreshold` 的实数像精确等于 \(\gamma\)。`HasDenominatorWeight` 对有限个有界整数计数进行有理数运算；`hasDenominatorWeight_iff` 把它与实数形式的经验权重证书连接起来。证书沿同态推送时，计数仍是自然数，总和与分母不变。

根删除测试枚举有限根集合和禁用成员的颜色映射。连同 rainbow、symmetric 和同态存在性测试，全部成员资格都由有限搜索决定。对应文件为 [RationalWeights.lean](../SingletonTransfer/Palette/RationalWeights.lean)、[FiniteSearch.lean](../SingletonTransfer/Palette/FiniteSearch.lean) 和 [FiniteCatalogue.lean](../SingletonTransfer/Palette/FiniteCatalogue.lean)。

## 6. 配对守卫及 ordinary 的对称性

对基础条目 \(P_i\) 的每个未覆盖颜色对，选择两个不同元组位置，在其余 \(k-2\) 个位置放入新颜色并加入守卫元组。所有位置选择构成有限类型 `PairGuard.Options`。

代码按未覆盖的有序颜色对索引守卫。每个有序对恰增加 \(k-2\) 个新颜色；\(N+q^2\) 约束基础 \(P_i\) 的颜色数，扩张后的 \(E_i\) 使用自己的有限颜色类型。

一般扩张由 `PairGuard.palette` 定义，具有实际 inclusion \(P_i\to E_i\)，保持 rainbow，并覆盖全部源颜色对。若 \(P_i\) 单射映入一个 pair-covered 宿主，则宿主中的覆盖元组同时确定位置选择和新颜色的像，从而延伸为某个 \(E_i\) 到宿主的同态。

ordinary 扩张 `PairGuard.symmetricPalette` 加入守卫元组的全部坐标排列。它保持 rainbow 且为 symmetric；向目标延伸时明确使用目标的 `Symmetric` 条件。最优支撑、诱导并集和重新标号也保持对称性，所以 ordinary 目录与扩张始终处在 symmetric rainbow 类中。主要接口为 `PairGuard.exists_extension` 与 `exists_symmetric_extension`，见 [PairGuards.lean](../SingletonTransfer/Palette/PairGuards.lean)。

## 7. 乘积总接口与目录非空性

参数 gap、精确采样、整数证书、有限基础目录、有界稠密障碍和实际守卫扩张在 [ProductObstruction.lean](../SingletonTransfer/Theorems/ProductObstruction.lean) 中与上一阶段的 `Palette.exists_rootClass_factor_of_product_hom` 组合，得到以下总接口。

| 结论 | `Palette.GuardedCatalogue` 下的接口 |
|---|---|
| 稠密目标接收一个实际守卫因子 | `exists_factor_hom_of_capacity_lt` |
| 乘积映入每个相应稠密目标 | `product_hom_of_capacity_lt` |
| 原稿参数保证扩展目录非空 | `index_nonempty_of_parameters` |
| 乘积不能映入根类 | `product_not_hom_to_rootClass` |
| 从非空目录得到 rainbow 乘积 | `product_rainbow_of_parameters` |
| 一般与 ordinary 的组合结论 | `general_product_properties`、`ordinary_product_properties` |

目录非空性的证明从 \(\beta<1\) 出发。值为一的 `complete k Unit` 是对称目标；把它交给接收因子的定理，内部 cloning 便产生值仍大于 \(\beta\) 的实际 rainbow 宿主，再构造目录条目。这个接收定理先构造条目，不以目录非空为前提。有限类型实例负责有限枚举，非空证明则提供实际因子。

随后令 \(P=\prod_iE_i\)。若 \(P\to T\in\mathscr C_q\)，乘积选择命题将迫使某个 \(P_i\in\mathscr C_q\)，与目录条件矛盾。若 \(\lambda(Q)>\beta\)，先找到 \(E_i\to Q\)，再与乘积投影合成，便得到 \(P\to Q\)。

这给出原稿 `fu-eq:product-obstruction` 的两条性质：

\[
P\not\longrightarrow T\quad(T\in\mathscr C_q),
\qquad
P\longrightarrow Q\quad(\lambda(Q)>\beta),
\]

其中 ordinary 接收结论要求目标对称。`ordinary_product_properties` 的排除结论仍覆盖全部根类 palettes。

## 8. ordinary 障碍是实际简单超图

ordinary 分支中，所有因子 symmetric，乘积也 symmetric；非空目录提供一个 rainbow 因子，从而乘积 rainbow。[OrdinaryObstruction.lean](../SingletonTransfer/Theorems/OrdinaryObstruction.lean) 用 `Palette.toKGraph` 定义实际有限简单超图 `GuardedCatalogue.ordinaryGraph`，其顶点类型就是乘积的颜色类型，孤立顶点也保留。

`ordinaryGraph_toPalette` 证明精确等式

\[
G.\mathrm{toPalette}=P.
\]

因此同一个实际超图 \(G\) 满足：若 \(H\) 的 palette 属于根类，则不存在 \(G\to H\) 的超图同态；若

\[
\lambda(H.\mathrm{toPalette})>
\operatorname{ordinaryRootClassCapacity}(\mathcal A,q),
\]

则存在实际超图同态 \(G\to H\)。对应接口为 `ordinaryGraph_not_hom_to_rootClass`、`ordinaryGraph_hom_of_capacity_lt`，组合接口为 `ordinary_graph_properties`。它们直接使用 `KGraph.Hom`。

## 9. 验证与后续接口

源码编译、主要声明的公理审计及内核重放结果，以本阶段生成的 [final-summary.json](../verification/final-summary.json) 及其关联报告为准。

本页记录的 ordinary 图定理使用稠密条件 \(\lambda(H.\mathrm{toPalette})>\beta\)。第十阶段已将它接到普通 Turán 密度与同态禁类 Lagrangian 上确界，第十一阶段已完成面着色分支的超图实现 `fu-lem:face-compiler`；分别见 [phase10-ordinary-density.md](phase10-ordinary-density.md) 和 [phase11-face-compiler.md](phase11-face-compiler.md)。
