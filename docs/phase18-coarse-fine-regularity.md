# 第十八阶段：共同细分、两级正则化与实际密度保持

论文：*From forbidden families to single forbidden hypergraphs*。作者：Heng Li、Xizhi Liu。

第十七阶段完成了给定局部正则层级后的实际 profile 计数和共同标签清理。本阶段继续处理这些局部条件如何产生：证明多组实际边集的共同正则化、依赖粗分划参数的两级正则化、能量差对应的实际异常计数，以及通过少量上层改色消除异常 polyads 的接口。

## 1. 多层面标签的共同细分

`ComplexPartition.Labeling.Refines` 表示新面标签确定旧面标签。这一定义直接比较实际赋值上的标签，因此允许未实现的形式标签和空顶点类。

已证明细分的自反性、传递性以及对指标子集的限制。一个实际实现的细 profile 唯一确定一个粗 profile，其真实赋值集合、局部关系和下层边界均包含在对应粗集合中。每个粗 fiber 恰是其上实际细 fibers 的不交并；边集或异常集合与这些 fibers 相交后的计数也精确相加。

对两套标签函数，逐面取标签对构成共同细分。第 (j) 层标签数变为 (a_jb_j)，两套旧标签都被保留。新 profile 的真实 fiber、局部 cell 及下层边界恰好是对应旧集合的交。形式标签对可能没有实际赋值，这种情形仍保留在定义和计数中。

主要模块为 `ComplexRefinement`、`ComplexRefinementFibers`、`ComplexCommonRefinement`。

## 2. 多个颜色共同使用一个正则分划

给定初始下层面分划 (P_0)，以及有限颜色族 (E_j)，现在可以在所有颜色和所有 constituents 上同时正则化。这里每个 (E_{j,e}) 都是实际跨类顶点赋值组成的有限集；颜色可以重叠，也可以是一个真正着色的各颜色类。

对共同分划 (P)，将所有颜色、所有 constituents 的条件密度能量相加，记为 (mathcal E(P))。若颜色数至多为 (c)、指标数为 (m)，则

\[
0\le\mathcal E(P)\le c\binom mk.
\]

任一颜色在任一 constituent 上有至少 (delta) 的不正则质量时，已有的实际 witness refinement 使该项能量增加至少 (delta^4)。其余项由细分单调性保持不减。因此同一能量迭代能同时处理全部颜色，并保持对 (P_0) 的细分。

测试数可以是输出面类大小向量上的任意函数 (r(Q.\mathrm{size}))。统一类数上界先于顶点类大小、颜色类型和实际边集选择；参数函数不要求单调。

`FamilyFaceRegularityCounts` 进一步把结论写成实际坏赋值数以及实际超图坏 clique 数。`CellFamilyRegularity` 将输入专门取为上层实际标签的各颜色类：若每个上层面最多有 (c) 个标签，所有上层 cells 可以通过同一个下层面细分同时处理，逐 constituent 的异常计数总和至多为 (c\delta N_e)，其中 (N_e=\prod_{i\in e}|V_i|)。不同面的标签数可以不同；未使用的颜色和用于统一索引的空颜色均已处理。

## 3. 依赖粗分划输出的误差函数

设初始面分划的每个面至多有 (t_0) 个类。预先指定：

- 正函数 (delta(a)>0)，定义在所有自然数面类大小向量上；
- 测试数函数 (r(a,b)\in\mathbb N)，允许同时依赖粗、细两个向量；
- 一个正的能量差预算 (gamma)。

已经证明存在统一上界 (T)，在所有实际非空顶点类、初始分划及至多 (c) 个颜色的边集之前选定，使得存在实际分划 (P,Q) 满足：

\[
P\text{ 细化 }P_0,\qquad Q\text{ 细化 }P,
\qquad P.\mathrm{size},Q.\mathrm{size}\le T,
\]
\[
\mathcal E(Q)-\mathcal E(P)\le\gamma.
\]

对每个颜色和 constituent，(Q) 在测试数 (r(P.\mathrm{size},Q.\mathrm{size}))、误差 (delta(P.\mathrm{size})) 下的不正则质量小于该误差。

这条定理中的误差由**实际输出的粗分划**决定。它允许任意小、任意非单调的正误差函数；测试数则还可以依赖实际输出的细分划。

### 能量终止与统一类数界

固定当前粗分划 (P) 后，内层迭代使用固定的 (delta(P.\mathrm{size}))，产生满足所需正则性的 (Q)。若两者能量差大于 (gamma)，就将 (Q) 作为下一轮的粗分划。每个失败的外层步骤都支付至少 (gamma) 的能量，因此至多

\[
\left\lfloor\frac{c\binom mk}{\gamma}\right\rfloor+1
\]

步后必须得到所需的两级分划。

在当前类数上界确定后，可能的粗大小向量构成有限盒；对这些向量所需的内层类数界取最大值，再迭代有限次，即给出先于宿主的统一上界。`EnergyStabilization` 证明这一终止原理，`TwoScaleFaceRegularity` 使用实际共同正则化定理实现其中每个步骤。

## 4. 小能量差保持实际 polyad 密度

对细分 (Q\preceq P)，条件平均的精确正交恒等式给出

\[
\mathcal E(Q)-\mathcal E(P)
=\sum_{j,e}\mathbb E_x\bigl(d^Q_{j,e}(x)-d^P_{j,e}(x)\bigr)^2,
\]

其中 (d^P_{j,e}(x)) 是实际赋值 (x) 所在粗 polyad 中的实际边密度，(d^Q_{j,e}(x)) 同理。

令 (B_{j,e}) 是密度变化至少为 (eta>0) 的实际赋值集合。已证明

\[
\eta^2\sum_{j,e}\frac{|B_{j,e}|}{N_e}
\le\mathcal E(Q)-\mathcal E(P).
\]

取两级正则化的能量差预算为 (gamma=\varepsilon\eta^2)，便得到

\[
\sum_{j,e}\frac{|B_{j,e}|}{N_e}\le\varepsilon.
\]

这个异常比例总和已经同时计入全部颜色和 constituents。每个 (B_{j,e}) 的成员关系由细 profile 确定，而且恰是相应实际细 cells 的不交并；其体积和等于真实异常赋值数。在该集合以外，细分划密度与粗分划密度相差严格小于 (eta)。

一般加权版本还证明了平均绝对密度变化的平方界，并支持零质量 cells。实际 polyad 版本直接使用有限集的边数和体积，没有引入最小 cell 大小条件。

完整的存在性入口是 `FacePartition.exists_two_scale_density_bound`。它在给定有限指标集和全部数值函数后，先选择统一类数界，再处理任意实际顶点类、初始标签和颜色族。

## 5. 通过少量改色消除异常 polyads

对于上层实际着色，在每个细 polyad 上同时检查全部颜色。若全部颜色正则，就保留原着色；否则将整个 polyad 改成预先指定的一个颜色。

已证明这一修改得到的每个颜色类，在每个细 polyad 上都满足相对于其**修改后实际密度**的正则性。好 polyads 上的着色完全保留；坏 polyads 上的着色是常值。空 polyads 的实际密度为零，也包含在结论中。

实际修改赋值数至多为各颜色不正则赋值数之和。因此，将该操作接到上层 cells 的共同正则化后，每个 constituent 上的修改数至多为

\[
c\delta N_e.
\]

这给出保留下层初始分划、上层字母表不变的实际正则近似。上层标签允许在上述少量赋值处改变；修改后颜色密度由实际计数确定。

## 6. 与完整多层定理的衔接

本阶段已提供共同细分、共同正则化、两级能量稳定、实际密度保持和少量改色正则近似。接下来需要把这些操作组织为完整的多层构造，同时满足每层边界兼容、指定目标密度 (1/a_j)、等分、初始结构要求以及最终输出参数处的低层误差要求。

当前两级结论使用 (delta(P.\mathrm{size}))，其中 (P) 是粗分划；少量改色结论使用修改后的实际密度。这两个结论尚未给出完整等分多层分划。宿主到最终 reduced 对象的组装，以及顶层误差先于低层密度选择的强嵌入，也仍是后续任务。完整 uniform 密度等式继续保留为待完成项。

## 模块与核验入口

| 内容 | 新模块（位于 `SingletonTransfer/Regularity/`） |
|---|---|
| 多层标签细分与实际集合聚合 | `ComplexRefinement`、`ComplexRefinementFibers`、`ComplexCommonRefinement` |
| 多颜色共同面正则化 | `FamilyFaceEnergy`、`FamilyFaceRegularity`、`FamilyFaceRegularityCounts` |
| 上层实际 cells 的共同正则化 | `CellFamilyRegularity` |
| 两级能量终止与有界存在性 | `EnergyStabilization`、`TwoScaleFaceRegularity` |
| 实际密度变化与异常 profiles | `EnergyTransfer`、`FaceEnergyTransfer`、`FamilyEnergyTransfer`、`DensityChangeProfiles` |
| 正则化与密度保持的统一入口 | `TwoScaleDensity` |
| 少量改色的正则近似 | `RegularizeLabels`、`CellRegularization` |

逐项 Lean 声明见 `docs/theorem-map.json`。统一构建、主要声明公理审计、陈述查询、有限内核例和空环境内核重放的结果见 `verification/final-summary.json`。

本阶段新增 16 个数学模块、1,933 行 Lean 源码和 127 个公开声明。统一验证涵盖 294 个模块、39,808 行源码；1,338 项主要声明的公理审计、1,346 项陈述查询和七份检查文件中的 41 个内核例全部通过，编译零警告。本轮编译 16 个新模块及更新的总入口，另有 277 个数学模块在源码和编译产物哈希核对后复用。全部主要声明及其传递依赖通过从空环境开始的 Lean 内核重放，耗时 61.741 秒。

内核例包括未实现的共同标签组合、重叠颜色的精确能量、非单调误差与类数函数、零质量 cells、空 polyads、实际改色及好 profile 保持，以及同一 parity 边集与非边集的共同两级正则化。在最后一例中，密度变化至少 (1/4) 的实际赋值比例对全部颜色求和后至多为 (1/8)。源码检查未发现证明空洞、自定义公理、`native_decide` 或不安全证明声明。
