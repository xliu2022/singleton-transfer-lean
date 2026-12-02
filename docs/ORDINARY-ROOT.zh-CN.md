# 普通密度分支：根扩张的容量公式

这一单元把论文中“加入根之后，最优密度如何变化”这一段变成了具体有限对象上的证明。证明链从无序超图的边集出发，经过加权调色板，得到根扩张的精确 Lagrangian；再通过只复制数据顶点，把允许重复数据颜色的构造逼近为普通超图。

本文档记录第二阶段的**显式根扩张及其家族的容量公式**。第三阶段已经完成完整根类的表示、容量公式及有界诱导障碍，详见 `ROOT-CLASS.zh-CN.md`。第八阶段已将加权乘积引理、矩估计和坐标预算接成完整的乘积选择命题，详见 [PRODUCT-SELECTOR.zh-CN.md](PRODUCT-SELECTOR.zh-CN.md)。论文整个 ordinary 禁图转移定理还需要有限目录与守卫构造，以及普通密度接口。

下文的 Lean 名称都位于 `SingletonTransfer` 命名空间下。

## 1. 超图、调色板与归一化

`KGraph k V` 用有限无序边集表示一个 $k$-一致超图，顶点类型 `V` 单独保留，因此孤立顶点也属于对象。`Palette k V` 的允许元组是有序的；若所有元组都没有重复颜色，并且对坐标置换封闭，就能与普通超图互相转换。

对非负、总和为一的权重 $w$，定义

\[
\Lambda_P(w)=\sum_{(x_1,\ldots,x_k)\in P}\prod_{i=1}^k w(x_i),
\qquad
\lambda(P)=\max_w\Lambda_P(w).
\]

非空有限颜色集上，最大值确实达到；空颜色集的 Lagrangian 定义为零。一个无序边对应 $k!$ 个有序元组，因此

\[
\Lambda_{G.\mathrm{toPalette}}(w)
 =k!\sum_{e\in E(G)}\prod_{v\in e}w(v).
\]

这一步固定了论文与 Lean 之间的归一化，后面的所有容量都采用同一个定义。

| 数学内容 | Lean 定理或定义 |
|---|---|
| 超图转为对称、无重复元组的调色板 | `KGraph.toPalette`、`KGraph.toPalette_rainbow`、`KGraph.toPalette_symmetric` |
| 每条边的 $k!$ 个排列 | `KGraph.card_toPalette`、`KGraph.weightedValue_toPalette` |
| 最大值达到 | `Palette.exists_weightedValue_eq_lagrangian` |
| 同态推出 Lagrangian 单调性 | `Palette.Hom.lagrangian_le` |
| 复制颜色保持 Lagrangian | `Palette.lagrangian_clone`、`Palette.lagrangian_blowup` |

同态单调性的证明直接把源权重按映射合并到目标颜色上；复制颜色则有投影和选取代表两个方向的同态。

## 2. 实际构造的根扩张

`Palette.rootExtension P q` 的颜色集是 `V ⊕ Fin q`。它保留原来的数据元组，并加入所有至少使用一个根、且没有重复根的元组。混合元组可以重复数据颜色。

令根的总权重为 $s$。对应的标量函数是

\[
B_{q,k}(s)=\sum_{j=0}^k\binom kj\frac{(q)_j}{q^j}
 s^j(1-s)^{k-j},
\]

\[
\Phi_{q,k}(a)=\max_{0\le s\le1}
 \bigl\{B_{q,k}(s)-(1-a)(1-s)^k\bigr\}.
\]

它们在 Lean 中分别是 `bernstein`、`phiObjective` 和 `phi`。`Palette.rootPolynomial_eq_sum` 从实际允许元组出发，按根所在的位置分组，证明了这项展开；二项式系数来自根位置的选择，下降阶乘来自不同根的有序安排。

当 $q>0$、$k>0$，且数据颜色集非空时，得到

\[
\boxed{\lambda(R_q(P))=\Phi_{q,k}(\lambda(P)).}
\]

对应定理是 `Palette.lagrangian_rootExtension_eq_phi`。上界适用于任意概率权重；下界取原调色板的最优权重，把它缩放到总质量 $1-s$，并给每个根质量 $s/q$。这组具体权重由 `Palette.rootWeight` 定义，其值由 `Palette.weightedValue_rootExtension_rootWeight` 精确计算。

## 3. 根权重为什么可以取相等

关键不等式已单独证明：当 $q>0$ 时，若根权重 $b_1,\ldots,b_q\ge0$，总和为 $s$，则

\[
\sum_{f:[j]\hookrightarrow[q]}\prod_{i=1}^j b_{f(i)}
 \le (q)_j\left(\frac{s}{q}\right)^j.
\]

证明先处理初等对称和。把任意两个坐标替换成它们的平均值，总质量不变，初等对称和不减。随后在紧的权重单纯形上取最大值，并在所有最大值点中选取平方和最小的一个。如果两个坐标不同，平均它们会让平方和严格下降，矛盾。因此存在等权最大值点。

最后，每个 $j$-元素集合有 $j!$ 个排列，把无序的初等对称和转换为有序的不同根元组质量。

核心定理：

- `RootBalance.le_uniform_of_average`：连续目标函数的通用平均化原理。
- `RootBalance.elementary_le_uniform`：初等对称和的等权上界。
- `Palette.distinctMass_eq_factorial_elementary`：有序质量与初等对称和的精确关系。
- `Palette.distinctMass_le_uniform`：根扩张计算使用的最终不等式。

标量部分还证明了 `phi_exists_max`、`phi_mono` 和 `continuous_phi`。其中 `abs_phi_sub_le` 给出 1-Lipschitz 界；`phi_lt_one` 说明 $q>0$、$k\ge2$、$a<1$ 时，$\Phi_{q,k}(a)<1$。三一致情形的公式

\[
B_{q,3}(s)=1-\frac{3s^2}{q}+\frac{2s^3}{q^2}
\]

对应 `bernstein_three`。

## 4. 只复制数据顶点的普通超图逼近

普通超图还要求数据顶点也不重复。构造时把每个数据颜色复制成 $L$ 份，平均分配其原有权重；**根的数量和权重保持原样**。然后删去所有含重复顶点的元组，得到 `((P.blowup L).simpleRootExtension q)`。

完整根扩张中已经没有重复根，因此删掉的元组只可能发生数据副本碰撞。每个数据副本的权重至多 $1/L$，对坐标对应用有限并集界，得到

\[
\lambda(R_q(P))-\frac{\binom{k}{2}}{L}
 \le\lambda\bigl((P.\mathrm{blowup}\ L).\mathrm{simpleRootExtension}\ q\bigr)
 \le\lambda(R_q(P)).
\]

这里 $L>0$，下界使用非空数据颜色集。第四阶段按坐标对 $i<j$ 计数，将原接口的 $k^2/L$ 改进为上述精确常数；原有接口继续保留。

| 数学内容 | Lean 定理 |
|---|---|
| 复制数据后的完整加权值精确不变 | `Palette.weightedValue_rootExtension_blowup` |
| 只计算可重复颜色的碰撞损失 | `Palette.weightedValue_rainbowPart_ge_choose` |
| 具体权重下的 $\binom{k}{2}/L$ 误差 | `Palette.weightedValue_simpleRootExtension_blowup_ge_choose` |
| Lagrangian 的上下界 | `Palette.lagrangian_simpleRootExtension_blowup_ge_choose`、`Palette.lagrangian_simpleRootExtension_blowup_le` |
| 任意给定误差的有限逼近 | `Palette.exists_simpleRootExtension_blowup_approx` |

对对称数据调色板，删去重复元组后仍然对称，因而对应普通超图。特别地，`KGraph.rootBlowup` 直接从无序超图 `G` 构造新无序超图；`KGraph.rootBlowup_toPalette` 证明它与上述调色板构造完全一致。其顶点数是 $L|V(G)|+q$。

## 5. 对显式家族取上确界

设 $(P_i)_{i\in I}$ 是一个非空调色板族，每个颜色集有限且非空；指标集 $I$ 可以无限。`Palette.familyCapacity` 定义其 Lagrangian 上确界。利用 $\Phi$ 的单调性和连续性，`Palette.familyCapacity_rootExtension_eq_phi` 给出

\[
\sup_i\lambda(R_q(P_i))
 =\Phi_{q,k}\left(\sup_i\lambda(P_i)\right).
\]

再对每个 $P_i$ 的所有正整数倍数据复制取上确界，`Palette.ordinaryRootFamilyCapacity_eq_phi` 给出

\[
\sup_{i,\,L\ge1}
 \lambda\bigl((P_i.\mathrm{blowup}\ L).\mathrm{simpleRootExtension}\ q\bigr)
 =\Phi_{q,k}\left(\sup_i\lambda(P_i)\right).
\]

这两项等式仍以 $q>0$、$k>0$ 为假设。对普通无序超图的解释，取对称数据族，或直接取 $P_i=G_i.\mathrm{toPalette}$。

此处形式化的家族由**显式根扩张及其数据复制构造**组成。第三阶段已定义论文中按“至多 $q$ 个根，删去根后属于 deficient 类”描述的完整 $\mathscr C_q$，并证明其表示关系与容量公式，见 `ROOT-CLASS.zh-CN.md`。本节的族等式仍按上述具体构造集合读取。

## 6. 后续证明的接口

`Palette.prod`、`Palette.pi` 及 `Palette.hom_pi_iff` 已提供乘积对象、投影和同态的泛性质。第四、第五阶段又完成最小最优支撑、驻点等式、实际 Hall 运输、混合核、有限乘积独立集界、重坐标截面和精确团边缘分布。第六阶段证明 `fu-lem:moments` 的最优颜色权重与二阶矩界，并推出小颜色集的质量界。第七阶段完成 `fu-lem:budget`，将这些质量界转成某个坐标承担至少 \((1-4\kappa)q\) 个根的结论。相应范围见 `WEIGHTED-PRODUCT.zh-CN.md`、`HEAVY-SECTIONS-CLIQUES.zh-CN.md`、`OPTIMAL-MOMENTS.zh-CN.md` 和 [COORDINATE-BUDGET.zh-CN.md](COORDINATE-BUDGET.zh-CN.md)。

第八阶段已经从原稿的 \(q\ge Q(k,h)\) 完成 `fu-prop:selector`。最终入口 `Palette.exists_rootClass_factor_of_product_hom` 不附加核或 profiles 的存在前提，结论保留完整源颜色集；详情见 [PRODUCT-SELECTOR.zh-CN.md](PRODUCT-SELECTOR.zh-CN.md)。后续证明可以直接使用这些对象和结论：

1. **使用已完成的坐标预算。** `Palette.optimal_subset_weight_le_min` 和 `CoordinateBudget.exists_heavy_coordinate_of_min` 已经接通，保留原稿的实数幂阈值 \(2^{-8b^2}\) 和系数 \(4\)。palette 应用分别提供实数和自然数 \(q\) 的接口；\(n_i\) 计算分配到坐标的根数，允许多个根使用同一切片颜色，只要求不同颜色集合 \(S_i\) 满足 \(|S_i|\le n_i\)。
2. **完成有限目录与守卫构造。** 使用已经证明的乘积选择命题和有界诱导障碍，建立有限类型目录，得到映入所有较大密度对象、同时避开目标根类的有限乘积。
3. **接入普通密度接口。** deficient 调色板类、$\mathscr C_q$、根类表示与完整容量公式已经完成；普通 Turán 密度与相应 Lagrangian 上确界的等式仍需证明。

