# 第二十八阶段：固定能量容差与单秩宿主颜色正则近似

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li、Xizhi Liu

本阶段把第二十七阶段的局部重着色接口接到实际 two-scale 宿主构造。固定能量阈值先于粗细复杂度，原始 family-energy 差在层次编码中精确保留；小粗胞通过常色修复支付实际点数，从而在最终单秩颜色近似中去掉“每个非空粗胞都有正比例体积”的输入要求。

最终构造的对象是一对捕获初始低层 hierarchy 的实际粗细分划，以及同一组实际新颜色函数。新颜色在所有粗 polyads 上按其新实际密度正则，每个面的真实编辑比例受控。输出误差可以是实际粗尺寸向量的任意正函数，测试数可以是实际粗细尺寸向量的任意正整数函数，无需单调性。

这个结果不宣称被替换的低层 hierarchy 已经 balanced 或 equitable，也不宣称原来未改色的宿主在全部粗胞上正则。完整多秩宿主迭代、最终完整参数向量处的误差安排和最终 reduced 组装仍是后续主线。

## 1. 固定能量阈值需要出现在公开声明中

第二十七阶段在内部使用了 \(\varepsilon=\nu/(c+1)\)，但公开重着色定理只写“存在正的 \(\delta,\varepsilon\)”。当输出误差和体积参数随粗复杂度改变时，不能仅从这个存在性结论推出一条统一的正能量阈值。

`FixedEnergyFaceRebalance` 新增三个公开定理：

- `exists_weak_face_colour_rebalance_fixed_energy`；
- `exists_weak_face_colour_rebalance_fixed_energy_actual`；
- `exists_weak_face_colour_rebalance_fixed_energy_on_coarse_cells`。

每色的原始能量前提都明确写成
\[
\mathcal E_{\mathrm{fine}}(1_{f_j})-
\mathcal E_{\mathrm{coarse}}(1_{f_j})
\le\left(\frac{\nu}{c+1}\right)^2.
\]
能量阈值只依赖颜色数 \(c\) 和编辑预算 \(\nu\)。源误差仍可依赖所需正则误差与给定粗胞体积尺度，但先于细标签界和测试数选定。

证明沿用已有数值及浓缩参数，舍弃其中存在性返回的能量见证，直接把固定的 \(\nu/(c+1)\) 传给实际全局重着色构造。由
\[
\frac c2\frac{\nu}{c+1}\le\frac{\nu}{2}
\]
支付编辑主项，规模阈值支付整数舍入项。

第三个端点允许指定 `selected : A → Prop`，只对选中的非空粗胞要求体积下界并证明正则性。`SelectedCoarseRebalance` 已在通用实际能量组合层证明这个限制：底层计数构造仍控制所有粗胞，公开端点导出坏点保持、选中粗胞的正则性和全域编辑界。

## 2. 过小粗胞的实际常色修复

`SmallCoarseRepair` 定义
\[
h(x)=
\begin{cases}
g(x),&|\Omega_{\mathrm{coarse}(x)}|\ge\tau,\\
c_0,&|\Omega_{\mathrm{coarse}(x)}|<\tau.
\end{cases}
\]
对应实际函数为 `collapseSmallLabelCells`。

在大粗胞上，\(h\) 与 \(g\) 逐点相等，因此其新实际密度和正则性完全相同。在小粗胞上，\(h\) 为常色，任意颜色的相对密度都是 \(0\) 或 \(1\)，并在任意正误差下正则。空胞也由同一接口处理。

每个新改动点都属于小粗胞赋值集，因此
\[
|\{g\ne h\}|\le |A|\tau,
\qquad
|\{f\ne h\}|\le|\{f\ne g\}|+|A|\tau.
\]
这些是实际有限集合的包含关系和基数界，不依赖粗胞等大或均匀分布。

这里允许引入固定默认颜色。该完成步骤不承诺保留每个粗胞的旧颜色支持，也不承诺保留第二十七阶段构造中全部坏细胞的原色；它使用明确的额外编辑预算换取小粗胞的正则性。

## 3. 无粗体积前提的实际面重着色

`exists_volume_free_face_colour_rebalance` 先接受粗标签数上界 \(H\)、所需误差 \(\gamma>0\) 和总编辑预算 \(\nu>0\)，再选择源误差。其余细复杂度、测试数、指标类型和所有实际数据都随后量化。

构造取
\[
\gamma_0=\min\{\gamma/2,1/2\},\qquad
\mu=\nu/2,\qquad
\rho=\frac{\nu}{2(H+1)}.
\]
只对满足
\[
|\Omega_\alpha|\ge\rho n^k
\]
的粗胞调用选中粗胞版本。其每色能量阈值固定为
\[
\left(\frac{\nu}{2(c+1)}\right)^2.
\]
得到的 \(g\) 编辑至多 \((\nu/2)n^k\)。在每个大粗胞上，将旧密度中心改为新实际密度，误差为 \(2\gamma_0\le\gamma\)。

随后把全部小粗胞常色化。由于 \(|A|\le H\)，额外代价至多
\[
|A|\rho n^k\le\frac{\nu}{2}n^k.
\]
最终同一个 \(h\) 在每个非空粗胞上达到新实际密度处的 \(\gamma\) 正则性，并满足
\[
|\{f\ne h\}|\le\nu n^k.
\]

该定理明确需要等大顶点类，细胞是实际一面测试，且粗胞本身属于所用测试族。它不需要任何粗胞体积下界。源正则输入仍是逐颜色的弱细正则性，能量输入仍是同一个旧颜色函数的实际粗细能量差。

## 4. 任意粗细参数函数与统一规模阈值

对实际面分划 \(P,Q\)，源误差选择为完整粗尺寸向量的正函数 \(\delta(P.\mathrm{size})\)。它在共同标签界 \(T\) 之前选定。

原有 `ScheduledFaceRebalance` 证明了保留粗体积前提的版本；它还构造实际 profile 父映射，并给出任意双参数函数在有限盒上的统一上界。无粗体积版本则使用 `VolumeFreeScheduledFaceRebalance`。

对任意尺寸向量 \(a\)，粗 profile 数可以由只依赖 \(a\) 的整数 \(H(a)\) 控制。细尺寸向量的各坐标至多为 \(T\) 时，每个实际 \(k\)-面上的 fine profile 数至多为 \(T^k\)。因此可以按 \(H(a)\)、\(\gamma(a)\)、\(\nu\) 选择正的 \(\delta(a)\)，随后对共同界 \(T\) 选择统一阶数阈值。

实际测试数 \(r(a,b)\) 不要求单调。对所有 \(a,b\) 位于有限盒的情况，分别取得所需阈值并取有限最大值即可。这个最大值在 \(T\) 之后、全部实际顶点类和分划之前选择；它不会被用来重新决定 \(T\)。

实际 refinement 产生的父映射满足
\[
P.\mathrm{profile}(x)
=\mathrm{parent}(Q.\mathrm{profile}(x)).
\]
父映射在未实现的 profile 上也有定义，而在实际赋值上精确相容。`Q.badMass` 与实际不正则赋值数的恒等式，以及等大类给出的 \(|X|=n^k\)，在接口内部完成归一化转换。

## 5. 层次编码保留原始能量差

`HierarchyTwoScaleEnergy` 包含三个端点。

### 实际能量恒等式

`ComplexPartition.partitionEnergy_absorbFacePartition` 证明：将捕获初始 hierarchy 的实际 face partition 吸收为 hierarchy 后，它们按实际赋值划分的纤维完全相同，因而对任意权重 \(\mu\) 和任意实值函数 \(F\)，
\[
\mathcal E_\mu(\mathrm{absorbed\ hierarchy},F)
=\mathcal E_\mu(\mathrm{face\ profiles},F).
\]
这不是一个近似能量估计，没有额外损失。

### 保留原始能量的共同粗细构造

`ComplexPartition.exists_hierarchy_two_scale_energy_bound` 在实际宿主、初始 hierarchy 和关系族之前选择统一 \(T>0\)，输出同一对 \(P,Q\)，使它们捕获原初始 hierarchy、\(Q\) 细化 \(P\)、两者标签数有界、\(Q\) 具有所需弱正则性，并保留
\[
Q.\mathrm{familyEnergy}(E)-P.\mathrm{familyEnergy}(E)\le\zeta.
\]

这一步直接使用原始两尺度正则性定理，不经过仅记录“大密度变化事件质量”的包装。由每个 constituent 能量增量的非负性，同一 family gap 控制每个颜色和每个实际面的能量差。

### 吸收为同一组实际 hierarchy

`ComplexPartition.exists_two_scale_host_hierarchy_energy_bound` 进一步给出实际吸收后的 \(C,D\)，保留原来较小秩的标签、实际 polyad 纤维、弱坏赋值质量，以及原始和吸收后两种能量表达式的同一界。

这一编码证明相容性和实际等价纤维，不证明新替换层的 balance 或 equitability。

## 6. 同一个宿主上的单秩正则颜色近似

最终的 `ComplexPartition.exists_host_colour_regular_approximation_bound` 在 `JointHostColourApproximation` 模块中将上述构造放在同一次存在性证明中。

固定秩 \(k\)、指标数 \(m\)、颜色数 \(c\)、初始 hierarchy 的字母表、编辑预算 \(\nu>0\)、任意正误差函数 \(\gamma(a)\)，以及任意正测试数函数 \(r(a,b)\)。构造顺序为：

1. 由无粗体积重着色端点选择正源误差函数 \(\delta(a)\)；
2. 固定
   \[
   \zeta=\left(\frac{\nu}{2(c+1)}\right)^2;
   \]
3. 调用保留 raw gap 的 hierarchy 两尺度定理，先取得统一 \(T\)；
4. 在尺寸向量的有限盒上取得统一 \(N\)；
5. 对随后给出的实际等大顶点类、初始 hierarchy 和宿主颜色族，构造同一对 \(P,Q\) 和同一组新颜色函数。

每个实际 \(k\)-面的新颜色在所有非空粗 polyads 上，以新实际密度达到
\[
\gamma(P.\mathrm{size})
\]
正则，测试族为
\[
\mathrm{FaceTest}\bigl(r(P.\mathrm{size},Q.\mathrm{size})\bigr).
\]
该面的真实编辑数至多为 \(\nu n^k\)。

复杂度界和规模阈值都先于实际宿主输入。原来的粗胞体积前提已经通过小粗胞的实际修复消去，弱细正则性和小能量差也由同一实际 two-scale 构造供应。

## 7. 本阶段的精确边界

已闭合的是单个秩上的宿主颜色正则近似。输出误差在实际粗尺寸向量处求值；它不是任意最终完整多层向量处的误差。

后续仍需构造共享低层标签的多秩体系，同时保持正则性、近等分、实际 profile balance、必要的初始结构和最终参数依赖。常色修复解决小粗胞上的颜色正则性，不会让这些粗胞本身突然具有正比例体积；对于需要非空且均衡 hierarchy cells 的后续层，仍须由真正的层次构造供应这些性质。

最终 host-to-reduced 组装还需使用这些实际多层输出，结合父类型碰撞、异常质量、计数和嵌入预算。完整 uniform 密度恒等式仍未宣告完成。另一个需要单独处理的问题是多轮改变源颜色后如何组织能量记账；本阶段每次能量稳定化针对固定的原始颜色族。

## 8. 源码与验证入口

本阶段源码位于 `SingletonTransfer/Regularity/`：

| 模块 | 内容 |
|---|---|
| `SelectedCoarseRebalance` | 只在指定粗胞上转换 discrepancy 预算为正则性 |
| `SmallCoarseRepair` | 实际小粗胞常色修复、正则性与真实编辑计数 |
| `FixedEnergyFaceRebalance` | 公开固定能量阈值的统一面重着色 |
| `HierarchyTwoScaleEnergy` | 初始 hierarchy 捕获、实际吸收和 raw energy gap |
| `ScheduledFaceRebalance` | 实际 profile 父映射与双参数有限盒阈值 |
| `VolumeFreeFaceRebalance` | 不假设粗胞体积下界的实际面重着色 |
| `VolumeFreeScheduledFaceRebalance` | 任意实际粗误差函数和粗细测试函数的统一无体积版本 |
| `JointHostColourApproximation` | 同一实际宿主上的共同粗细分划和正则近似颜色族 |

完整导出声明记录在 `verification/phase28-declarations.json`；原稿对应和条件记录在 `docs/theorem-map.json`。

## 9. 本次最终核验记录

本阶段新增 **8 个数学模块、1,232 行 Lean 源码、22 个定理和 1 个定义**。统一验证覆盖 **416 个模块、58,262 行源码、2,149 项主要声明公理审计和 2,157 项陈述查询**，编译零警告。本轮从源码编译全部新模块与总入口，复用 407 个源码及产物哈希匹配的数学模块。全部主要声明及传递依赖通过独立空环境内核重放（72.621 秒）。公理依赖仅为允许的 Classical.choice、Quot.sound、propext；证明空缺、自定义公理、native_decide 和不安全证明声明均为零。本阶段未另增有限例检查。完整核验记录见 verification/phase28-audit-summary.json。
