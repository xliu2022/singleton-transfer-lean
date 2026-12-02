# 第二十七阶段：同名颜色重平衡、能量改色界与弱细分划的统一重着色

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li、Xizhi Liu

本阶段完成第二十六阶段明确留下的三个构造接口：指定整数大小的同名颜色重平衡、任意概率目标的整数舍入，以及实际不交细胞上的 discrepancy 汇总。它们已接成一个实际全局颜色函数，粗细分划的能量差控制该函数的真实改色数。

含异常细胞的版本只在好细胞上要求正则性和随机浓缩；坏点保留原色。粗边界上的误差支付该粗胞中的实际坏点数。统一面测试端点进一步用逐颜色的坏赋值质量和细标签数上界自动处理不正则细胞、过小细胞、有限测试浓缩与整数舍入。

本阶段没有构造完整的有界宿主适配多层体系。粗细结构、粗胞正体积下界与能量稳定性仍是最终组合定理的实际输入；它们与最终全参数向量处误差函数的联合实现继续是主线剩余工作。

## 1. 指定整数目标与精确改色成本

设旧颜色函数为 `f : X → Fin c`，旧色大小为 \(m_i\)，指定的新大小为 \(n_i\)，且
\[
\sum_i m_i=\sum_i n_i=|X|.
\]

`exists_colour_rebalance_transport` 构造非负整数运输矩阵 \(w_{ij}\)，行和为旧大小，列和为目标大小。它保留足够的对角运输，使非对角总量至多为
\[
\sum_i(m_i-n_i)_+
=\frac12\sum_i|m_i-n_i|.
\]
这里的正部在 Lean 中是自然数减法，之后再转换到实数。等式由 `sum_nat_sub_eq_half_sum_abs` 在相同总量的假设下证明。

`card_changedLabels_eq_off_diagonal` 将实际改色集合的大小精确识别为运输矩阵的非对角质量。接着，对每个旧颜色按已固定的整数运输量随机拆分，构造同一新函数 \(g\)。拆分满足指定的全部交叉大小，因此每个新颜色有精确大小 \(n_j\)。

随机测试精度只影响测试计数的误差。它不会另行增加改色成本，因为实际改色数已经由同一运输矩阵控制。这与先随机着色、再用额外改色修正目标大小的预算不同，是后续能量界能够单独支付编辑损失的关键。

若所有源颜色在实际环境 \(\Omega\) 上以其实际密度达到 \(\delta\) 正则，随机计数容差为 \(\theta|\Omega|\)，则 `RandomSplit.exists_prescribed_colour_rebalance_discrepancy` 给出目标密度 \(n_j/|\Omega|\) 处的 discrepancy 参数
\[
K=c(c+1)\theta+c\delta.
\]

## 2. 任意概率目标的舍入与零颜色

对任意有限颜色集、概率向量 \(p\) 和自然数 \(N\)，
`exists_prescribed_density_targets_strict` 构造整数 \(n_j\)，满足
\[
\sum_jn_j=N,\qquad |n_j-p_jN|<1,\qquad p_jN=0\Longrightarrow n_j=0.
\]
构造使用整数下取整，再仅在有小数余量的坐标上补齐缺额。定理允许 \(N=0\)，并且不要求所有目标概率严格为正。

`RandomSplit.exists_density_colour_rebalance_counts` 将舍入与上一节的同名颜色运输接在同一次实际构造中，得到：

- 每个新颜色的大小与 \(p_j|\Omega|\) 相差至多 \(1\)；
- 若 \(p_j=0\)，该新颜色严格为空；
- 每个允许测试 \(S\subseteq\Omega\) 满足
  \[
  |\operatorname{disc}(g_j,S,p_j)|\le K|\Omega|+1;
  \]
- 实际改色数满足
  \[
  |\{x:f(x)\ne g(x)\}|
  \le \frac{|\Omega|}{2}\sum_j
  \left|d(f_j,\Omega)-p_j\right|+\frac c2.
  \]

每个细胞的舍入只贡献加性常数；原颜色与目标的密度偏差则保留其实际体积权重。

局部统一端点 `RandomSplit.exists_density_rebalance_source_tolerance` 还证明：给定 \(c>0\) 和输出误差 \(\gamma>0\)，可以先选择源误差
\[
\delta=\frac{\gamma^2}{2(c+1)^2}>0,
\]
然后才接受秩、索引类型、测试数、正的环境体积下界和舍入预算。统一规模阈值位于全部实际顶点类、环境、旧颜色和目标分布之前。该端点保持零目标为空，正则性在指定目标 \(p_j\) 处陈述。

## 3. 不交细胞汇总与粗边界

对真正两两不交、并起来等于 \(\Omega\) 的细胞 \(\Omega_\beta\)，先证明 signed discrepancy 的精确可加性，再使用三角不等式。若各细胞分别以 \(d_\beta\) 为中心，则改成粗目标 \(d\) 的充分预算为
\[
\sum_\beta
\bigl(\varepsilon_\beta+|d_\beta-d|\bigr)|\Omega_\beta|
\le \varepsilon|\Omega|.
\]

这一求和没有容斥倍数，也没有把细标签数乘到主误差上。粗测试与各细胞求交后必须仍是相应合法细测试；这是明确的必要输入。

`DisjointCellRegularity` 同时包含一般有限标签纤维、实际 multilayer profile 纤维和实际 `FacePartition.Refines` 的专门化。对面分划，每个实际细胞都是一个 `FaceTest 1`，粗测试与其求交保持原测试数。

需要区分两种索引：

- 在实际父映射 `parent : B → A` 下，舍入项按 \(\{\beta:\operatorname{parent}(\beta)=\alpha\}\) 的槽位计数，空细胞槽位也可以被计入；
- `FacePartition.Refines.profilesInCell` 按细胞包含关系定义。空细胞包含在每个粗胞中，其实际体积贡献为零，但不能直接把这个索引集认作唯一父标签的纤维。

本阶段的实际全局重着色使用第一种精确父映射；粗胞舍入槽位数和全域舍入项都可以统一由 \(|B|\) 控制。

## 4. 同一个全局颜色函数与能量预算

给定实际映射
\[
\mathrm{coarse}:X\to A,\quad
\mathrm{fine}:X\to B,\quad
\mathrm{parent}:B\to A,
\]
并假设逐点精确关系
\[
\mathrm{coarse}(x)=\mathrm{parent}(\mathrm{fine}(x)).
\]

对每个实际细纤维构造局部颜色函数后，通过 `glueFiberLabels fine χ` 得到同一个全局 \(g\)。局部大小、测试误差和真实编辑数都来自这一次拼接。

取粗目标为旧颜色在该粗胞的实际密度：
\[
p_{\alpha,j}=d(f_j,\Omega_\alpha),\qquad
\Omega_\alpha=\mathrm{coarse}^{-1}(\alpha).
\]
空粗胞使用零色上的点质量，使目标分布在所有粗标签上都合法。在任意实际点处，其所属粗胞必非空，因此默认分支不会进入点上的能量比较。

设每个颜色的实际粗细能量差满足
\[
\mathcal E_{\mathrm{fine}}(1_{f_j})
-\mathcal E_{\mathrm{coarse}}(1_{f_j})
\le\varepsilon_j^2,\qquad \varepsilon_j\ge0,
\]
其中能量按实际有限集合 \(X\) 的均匀概率权归一化。`sum_colour_density_change_le_of_gaps` 给出
\[
\sum_{x\in X}\sum_j
\left|d(f_j,\Omega_{\mathrm{fine}(x)})
-d(f_j,\Omega_{\mathrm{coarse}(x)})\right|
\le |X|\sum_j\varepsilon_j.
\]

接入同一个 \(g\) 的编辑计数后：
\[
|\{f\ne g\}|
\le\frac{|X|}{2}\sum_j\varepsilon_j+\frac c2|B|.
\]

如果每个非空粗胞满足
\[
K|\Omega_\alpha|
+\#\{\beta:\mathrm{parent}(\beta)=\alpha\}
\le\gamma^2|\Omega_\alpha|,
\]
则 \(g\) 的每个颜色在该粗胞上以旧粗密度为中心达到 \(\gamma\) 正则。

`exists_energy_stable_colour_rebalance_regular_actual` 进一步在 \(\gamma\le1\)、粗胞本身是允许测试的条件下，将同一个 \(g\) 改为新实际密度处的 \(2\gamma\) 正则。它保持原来的实际改色界。最终能量端点的公开结论没有另外导出零支持断言；零目标为空的保证明确保留在上述局部与粗胞计数构造接口中。

## 5. 异常细胞只支付真实坏点质量

令 `good : Finset B`。仅对 \(\beta\in\mathrm{good}\) 要求源正则性、浓缩和测试覆盖。其余细胞上定义 \(g=f\)。

对粗标签 \(\alpha\)，记
\[
b_\alpha=
\left|\{x\in\Omega_\alpha:
  \mathrm{fine}(x)\notin\mathrm{good}\}\right|.
\]
`exists_exceptional_coarse_colour_rebalance_counts` 证明同一实际 \(g\) 满足
\[
|\operatorname{disc}(g_j,S,p_{\alpha,j})|
\le K|\Omega_\alpha|
+\#\{\beta\in\mathrm{good}:\mathrm{parent}(\beta)=\alpha\}
+b_\alpha.
\]

最后一项是该粗胞中的实际坏点数，而非坏标签比例。坏细胞上只用 \(p_{\alpha,j}\in[0,1]\) 给出的计数界，不再额外支付“坏点密度偏差”。

`exists_exceptional_energy_stable_colour_rebalance_regular` 将这一预算与能量界组合：上式右端不超过 \(\gamma^2|\Omega_\alpha|\) 时，每个非空粗胞达到所需正则性，且所有坏点保留原色。全域改色数仍至多
\[
\frac{|X|}{2}\sum_j\varepsilon_j+\frac c2|B|.
\]
坏点质量不被添加到编辑预算中；对应的新实际密度版本同样只把正则误差改为 \(2\gamma\)。

## 6. 过小细胞与弱正则性的实际例外预算

`smallCellAssignments fine τ` 是“所属实际细胞体积至多为 \(\tau\)”的全部点。对 \(\tau\ge0\)，
\[
|\operatorname{smallCellAssignments}|
\le |B|\tau.
\]
其与任意环境的交集也满足同一上界。

取 \(M\ge0\)、细体积下界 \(\rho_f>0\)，并定义好标签为：

1. 该细胞体积至少为 \(\rho_fM\)；
2. 每个旧颜色在该细胞上以实际密度达到 \(\delta\) 正则。

`WeakCellExceptionBudget` 的 `regularLargeLabelCells` 明确定义这一集合。若每个颜色所在不正则细胞的实际点数至多为 \(\delta M\)，且 \(|B|\le L\)，则全部坏点以及任意环境内的坏点都满足
\[
|\mathrm{bad}|
\le(c\delta+L\rho_f)M.
\]
证明将坏点包含到“小细胞赋值集”与逐颜色“不正则细胞赋值集”的并中，再对实际点计数。它不假设每个细胞都大，也不从“坏标签少”替代“坏点质量小”。

## 7. 统一参数顺序

给定 \(c>0\)、\(k\ge1\) 和 \(\gamma,\nu,\rho_c>0\)，
`exists_coarse_rebalance_face_parameters` 先选择
\[
\theta=\delta=
\min\left\{
\frac{\gamma^2}{8(c+1)^2},
\frac{\gamma^2\rho_c}{8(c+1)}
\right\},
\qquad
\varepsilon=\frac{\nu}{c+1}.
\]

此后才给细标签数上界 \(L\)，并选择
\[
\rho_f=\frac{\gamma^2\rho_c}{8(L+1)}>0.
\]
再给测试数 \(s\) 和有限有序索引类型 \(I\)，选择统一 \(N>0\)。

对 \(n\ge N\)，所有下面的预算同时成立：
\[
L\rho_f\le\frac{\gamma^2\rho_c}{8},\qquad
L\le\frac{\gamma^2\rho_cn^k}{8},\qquad
\frac{cL}{2}\le\frac{\nu n^k}{2},
\]
以及对每个 \(m\ge\rho_cn^k\)，
\[
Km+(c\delta+L\rho_f)n^k+L\le\gamma^2m.
\]
同一个阈值还供应全部实际面测试所需的指数失败概率小于 \(1\)，只要对应细胞体积至少为 \(\rho_fn^k\)。

量词顺序是
\[
(c,k,\gamma,\nu,\rho_c)
\ \longrightarrow\ 
(\delta,\theta,\varepsilon)
\ \longrightarrow\ L
\ \longrightarrow\ \rho_f
\ \longrightarrow\ (s,I)
\ \longrightarrow\ N
\ \longrightarrow\text{全部实际顶点类与颜色数据}.
\]
因此，源误差与能量容差先于细标签复杂度和面测试数；细体积阈值本身也先于面测试数。该结论仍允许依赖给定的粗胞体积下界 \(\rho_c\)。

仅假设各顶点类大小至多为 \(n\) 时，统一数值预算的基准是 \(n^k\)。只有在等大类假设下，才能将其直接识别为实际局部赋值总数。

## 8. 实际面测试组合端点

`Regularity.exists_weak_face_colour_rebalance` 的数学内容是：按照上一节的顺序先选源误差、能量容差与规模阈值，再接受等大实际顶点类及一个实际 \(k\)-面 \(e\)。在
\[
X=\operatorname{LocalVertices}(V,e),\qquad |X|=n^k
\]
上，给定精确相容的粗细标签与旧颜色函数，要求：

- 细标签数至多 \(L\)；
- 每个细纤维是实际 `FaceTest 1`；
- 每个非空粗胞体积至少为 \(\rho_cn^k\)；
- 每个颜色的实际不正则细胞赋值数至多为 \(\delta n^k\)；
- 每个颜色的粗细能量差至多为 \(\varepsilon^2\)。

构造出的同一个 \(g\) 满足所有非空粗胞上的 \(\gamma\) 正则性，中心为旧粗胞实际颜色密度，并且
\[
|\{f\ne g\}|\le \nu n^k=\nu|X|.
\]
构造中所有不属于上述大且正则细胞的点保留原色。

`Regularity.exists_weak_face_colour_rebalance_actual` 在 \(\gamma\le1\)、每个非空粗胞本身属于同一个 `FaceTest s` 测试族的条件下，给出同一 \(g\) 在新实际粗密度处的 \(2\gamma\) 正则性。参数顺序、坏点保持和实际编辑界均不改变。

实际证明逐项调用已经构造的参数、坏点计数、浓缩与能量端点；不存在额外的“任选一份可用参数”或“假设另有一个兼容的 \(g\)”前提。

## 9. 模块对应

| 模块 | 已完成的具体接口 |
|---|---|
| `PrescribedDensityTargets` | 概率目标严格整数舍入、零目标和半个 L1 编辑预算 |
| `PrescribedColourRebalance` | 同名颜色整数运输、指定大小随机拆分、测试误差与编辑成本分离 |
| `DisjointCellRegularity` | 一般不交细胞和实际 profile/face cells 的 discrepancy 汇总 |
| `DensityChangeRebalanceBudget` | 实际粗细能量差到按真实体积加权的 L1 密度变化 |
| `DensityColourRebalance` | 任意概率目标的同一次实际重着色及局部统一参数 |
| `CoarseColourRebalance` | 实际父映射下的全局拼接与逐粗胞测试计数 |
| `EnergyStableColourRebalance` | 实际旧粗密度目标、同一 \(g\) 的粗正则性与能量编辑界 |
| `SmallCellBudgets` | 过小实际细胞的总体积与任意环境内质量界 |
| `ExceptionalCoarseColourRebalance` | 好细胞构造、坏点保留原色、粗胞实际坏点预算 |
| `ExceptionalEnergyRebalance` | 含异常细胞的同一 \(g\) 的正则性与能量改色界 |
| `CoarseRebalanceParameters` | 源误差先于细标签界和测试数的统一数值与浓缩参数 |
| `WeakCellExceptionBudget` | 弱源正则性与小细胞的真实坏点并集预算 |
| `WeakFaceColourRebalance` | 等大实际顶点类上的统一面测试重着色组合 |

上述模块位于 `SingletonTransfer/Regularity/`。完整公开声明及行号由 `verification/phase27-declarations.json` 记录；与原稿主线的对应由 `docs/theorem-map.json` 记录。

## 10. 尚需完成的联合构造

本阶段闭合了“有能量稳定性的弱细分划如何提供少量实际改色，并使较粗结构正则”的局部构造。它仍然接受实际粗细结构、精确父映射、非空粗胞体积下界和能量差界。

既有 `TwoScaleFaceRegularity` 已能构造有统一大小界、弱细正则性和小能量差的实际粗细分划对。下一步需要把这种构造与粗胞体积下界、各秩共享的实际 hierarchy、兼容加层、解码编辑、近等分和逐秩 balance 联合实现，并使误差函数在最终完整复杂度向量处成立。源误差先于细复杂度的本阶段结论消除了一个具体依赖，但没有自动选择满足全部层级条件的最终复杂度向量。

之后仍需完成 actual host 到最终 reduced 对象的整合，包括父类型碰撞、必要的 coherent completion、异常质量与密度损失预算，再调用已证明的强计数和实际嵌入。完整 uniform 密度恒等式继续为未完成项；ordinary 主定理和直接 codegree 分支的已完成状态不变。

## 11. 本次最终核验记录

本阶段新增 **13 个数学模块、2,384 行 Lean 源码、53 个定理和 5 个定义**。统一验证覆盖 **408 个模块、57,020 行源码、2,126 项主要声明公理审计和 2,134 项陈述查询**，编译零警告。本轮从源码编译全部新模块与更新的总入口，复用其余 394 个源码及产物哈希均匹配的数学模块。全部主要声明及其传递依赖通过独立空环境 Lean 内核重放（71.763 秒）；公理依赖仅为允许的 Classical.choice、Quot.sound、propext。证明空缺、自定义公理、native_decide 和不安全证明声明均为零。本阶段未另增有限例检查；验证重点为所有新定理的实际证明与完整依赖重放。最终记录见 verification/phase27-audit-summary.json。
