# 第二十一阶段：保留完整初始体系的宿主正则化

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

## 已完成的存在性结论

本阶段把已有的宿主正则化接到了完整的多层标签体系上。现在可以先给定一个实际初始体系，再同时正则化一族顶层边集，并把得到的分划写回一个真正的兼容多层体系。所有旧标签信息都被保留，实际 polyads、坏点集和密度变化集合在转换前后完全相同。

主要入口是：

- `ComplexPartition.exists_host_hierarchy_regularity_bound`；
- `ComplexPartition.exists_two_scale_host_hierarchy_bound`。

这里及下文省略共同命名空间 `SingletonTransfer.Regularity`。

### 一个统一界，同时适用于所有实际初始体系和宿主

固定有限有序指标集 \(I\)、\(k\ge2\)、初始标签数函数 \(a\)、宿主边集的数量上界 \(c\)、正误差 \(\delta\)，以及测试数量函数 \(r\)。存在 \(t>0\)，使对任意有限非空顶点类 \((V_i)_{i\in I}\)、任意初始体系

\[
P_0:\operatorname{Labeling}(V,k-1,a)
\]

和至多 \(c\) 组实际顶层关系 \(E_{j,e}\)，都能构造：

- 一个实际面分划 \(Q\)，每个 \((k-1)\)-面的标签数不超过 \(t\)；
- 一个实际多层体系 \(R\)，其 \((k-1)\)-层使用统一字母表 \(\operatorname{Fin}(t)\)，更低层使用原有字母表。

输出满足以下结论。

1. **保留全部初始信息。** \(R\) 细化 \(P_0\)。对每个大小小于 \(k-1\) 的面，实际标签值保持原样；在被替换的 \((k-1)\)-层，新标签仍能确定旧标签。
2. **实际 cells 完全相同。** 对每个 \(k\)-面 \(e\) 和实际顶点选择 \(x\)，\(R\) 的局部完整 profile 中包含 \(x\) 的纤维，恰好等于 \(Q\) 中包含 \(x\) 的 polyad。
3. **实际坏体积受控。** 每个 \(E_{j,e}\) 的坏点数满足

   \[
   \frac{|\operatorname{Bad}_{R}(E_{j,e})|}
        {|\operatorname{LocalVertices}(V,e)|}<\delta.
   \]

   正则性使用 \(r(Q.\mathrm{size})\) 个面测试的并，并以该 cell 中的实际密度为中心。

界 \(t\) 先于顶点类、初始体系和全部实际边集选取。这里不要求顶点类等大，也没有额外的大规模假设。初始体系可以是任意实际标签体系，不需要先具有正则性或等分性质。

对真正的 \(k\)-一致超图宿主，`exists_hierarchy_host_face_regularity_bound` 在 \(k\ge3\) 时给出通常的团并正则性表述：坏 polyads 的实际无序 \(k\)-团数之和，小于 \(\delta\) 乘该面上的全部跨类顶点选择数。这个结论使用已证明的局部面测试与实际超图团测试之间的对应。

### 粗细两个体系，同时保持密度

进一步给定正函数 \(\delta(\cdot)\)、正数 \(\varepsilon,\eta\) 和测试数量函数 \(r(\cdot,\cdot)\)，可得到有共同统一界的粗、细面分划 \(P,Q\)，以及对应的多层体系 \(C,D\)，满足

\[
C\text{ 细化 }P_0,\qquad D\text{ 细化 }C.
\]

两套体系中所有低于 \((k-1)\)-层的标签值都等于初始值。细体系的坏点比例小于 \(\delta(P.\mathrm{size})\)，测试数量为 \(r(P.\mathrm{size},Q.\mathrm{size})\)。误差函数在**实际粗分划的标签数向量**处取值。

设 \(d_C(x)\)、\(d_D(x)\) 分别是 \(x\) 所在粗、细 cell 中的宿主密度，则同一输出满足

\[
\sum_j\sum_{e\in\binom I k}
\frac{\bigl|\{x:|d_D(x)-d_C(x)|\ge\eta\}\bigr|}
     {|\operatorname{LocalVertices}(V,e)|}
\le\varepsilon.
\]

这是对实际顶点选择的加权体积控制。转换到多层体系时，坏点集合与密度变化集合都保持精确相等，因而没有增加误差。

## 完整低层 profiles 如何进入宿主正则化

### 将整个局部体系编码为一个面标签

`Labeling.asFacePartition` 在每个 \((k-1)\)-面记录其所有已选择子面的完整 profile，然后只压缩实际出现的 profiles。两个实际顶点选择得到同一新标签，当且仅当它们的全部原有局部标签一致。

每个面所需的标签数至多为

\[
\prod_{j=1}^{k-1}a_j^{\binom{k-1}{j}}.
\]

当 \(a_1=1\) 时，可从 \(j=2\) 开始取积。这个界只依赖预先给定的标签数。

`FacePartition.CapturesHierarchy` 表示一个面标签足以确定上述完整局部 profile。该性质在普通面分划细化下保持。因此，把已有的有限族正则化应用于初始编码后，所得分划继续记住初始体系的每一层。

### 将所得面分划写回兼容体系

`Labeling.absorbFacePartition` 把 \(Q\) 的每个面标签单射地放入共同字母表 \(\operatorname{Fin}(t)\)，替换 \((k-1)\)-层，并保留所有更低层的标签。由 `CapturesHierarchy` 可证明，新体系细化整个旧体系。

核心集合等式是

\[
\operatorname{fiber}\bigl(R|_e,\operatorname{profile}_{R|_e}(x)\bigr)
=Q.\operatorname{cell}\bigl(e,Q.\operatorname{profile}(e,x)\bigr).
\]

一个非空的独立完整 profile 纤维与一个非空的实际 polyad 可以相互对应。共同字母表中没有被使用的标签允许产生空纤维；证明直接比较实际集合，无须假设所有形式 profiles 都被实现。

`ActualCellTransport` 将这个集合层面的对应推广到任意两个编码：只要两者对实际点定义同一个等价关系，包含每个点的 cell、cell 内密度、坏点集以及两个分划之间的密度变化集合就完全相同。

## 细化边界上的旧颜色：正则性与等分拆分

新的边界可能把一个旧颜色切成与原来比例不同的部分。本阶段给出相应的定量传递和实际拆分。

### 正则性在大边界上的传递

若旧关系 \(E\) 在 \(\Omega\) 上以 \(d\) 为目标密度满足误差 \(\delta\) 的正则性，且

\[
\Omega'\subseteq\Omega,\qquad
|\Omega'|\ge\rho|X|,\qquad 0<\rho\le1,
\]

则 \(E\cap\Omega'\) 在 \(\Omega'\) 上以同一 \(d\) 为目标，满足误差 \(\delta/\rho\) 的正则性。若 \(\Omega'\) 本身是允许的测试，且 \(\delta\le\rho\)，其实际密度与 \(d\) 的差仍至多为 \(\delta\)。

对满足全局计数预算的正则细化体系，第二十阶段的体积估计提供

\[
\rho=\frac{1-\sigma}{|\operatorname{Profile}(I,s,b)|}.
\]

`regularOn_refined_colour_of_regularCells` 把这一比率用于实际细化边界。改变旧 profile 的面自身颜色不会改变旧低层边界；因此每个旧颜色都可以限制到同一个新边界。限制后的集合恰好等于在新边界内按旧标签筛出的颜色块。

### 一个统一规模下界，同时拆分全部旧颜色

`RandomSplit.exists_equitable_regular_colour_refinement_bound` 固定 \(k\ge1\)、旧颜色数 \(a>0\)、每种旧颜色的细分数 \(q>0\)、面测试数量 \(s\) 和正参数 \(\theta,\rho\)，先选择 \(N\)。随后给定大小至多为 \(n\ge N\) 的顶点类、一个实际面、任意边界标签函数 \(b\) 和旧颜色函数 \(f\)，假设每个非空边界 \(\Omega_p=b^{-1}(p)\) 至少有 \(\rho n^k\) 个点，且每个旧颜色在该边界上以 \(1/a\) 为目标满足误差 \(\delta\) 的正则性。

若

\[
(q+2)\theta+\frac\delta q\le\gamma^2,
\qquad \delta\ge0,\quad\gamma>0,
\]

则存在一个实际新标签函数 \(g\)，取值于 \(\operatorname{Fin}(aq)\)，具有以下性质。

1. 把新标签解码为一对颜色后，第一分量恰好是 \(f\)。因此新分划保留每个点的旧颜色。
2. 对每个边界 \(\Omega_p\)、旧颜色 \(c\) 和新子颜色 \(j\)，记相应新 cell 为 \(S_{p,c,j}\)，则

   \[
   |S_{p,c,j}|=
   \operatorname{equitableTarget}\bigl(|\Omega_p\cap f^{-1}(c)|,q,j\bigr).
   \]

   所有旧颜色都被精确分成相应的商余数大小，空边界也包含在结论中。
3. 在每个非空边界上，每个新 cell 以 \(1/(aq)\) 为目标满足误差 \(\gamma\) 的正则性。
4. 若该边界本身是允许的面测试，则

   \[
   \left||S_{p,c,j}|-\frac{|\Omega_p|}{aq}\right|
   \le\frac\delta q|\Omega_p|+1.
   \]

统一下界与边界标签的类型及数量无关。每个“边界、旧颜色”纤维分别使用同一下界构造局部标签，再按点的实际旧标签拼接。该方法精确保留旧颜色内的等分大小；相对于整个边界，得到的是最后一个公式中的近似等分。检查文件用旧颜色大小为 \(3,1\)、各分成两块的例子验证了这一点：新块大小可以是 \(2,1,1,0\)。

## 并测试放大与先选顶层误差

本阶段还证明了一个关于实际有限集合的并测试放大估计。设 \(A_b\subseteq\Omega\) 是由有限非空指标集 \(B\) 参数化的允许测试，\(d\in[0,1]\)，并且 \(E\) 对任意 \(q\) 个允许测试的并具有绝对 discrepancy 界 \(\delta|\Omega|\)，其中 \(q>0\)。记

\[
D_E(A)=|E\cap A|-d|A|.
\]

则

\[
\left|\mathbb E_b D_E(A_b)\right|
\le \frac{\delta}{q}|\Omega|
  +\frac{q-1}{2}\,\mathbb E_{b,c}|A_b\cap A_c|.
\]

这里左侧是**平均有符号 discrepancy 的绝对值**。右侧的重叠项来自有放回独立抽取 \(q\) 个测试后，求和与取并之间的差。对每个点，其重复出现次数减一不超过出现位置对的数量，因而用两两交集即可控制这部分误差。

重叠平均还有精确二阶矩表达式：

\[
\mathbb E_{b,c}|A_b\cap A_c|
=\sum_x\bigl(\mathbb P_b[x\in A_b]\bigr)^2.
\]

也可以用逐点包含 \(A_b\) 的另一族集合的二阶矩作为上界。这一替代族不必本身是允许测试。

给定 \(\varepsilon>0\)，先选

\[
\delta=\frac{\varepsilon^2}{4}.
\]

随后对任意 \(\mu>0\)，取

\[
q=\left\lfloor\frac{\varepsilon}{2\mu}\right\rfloor+1.
\]

这个选择保证

\[
\frac\delta q+(q-1)\mu^2\le\varepsilon\mu.
\]

因此，在明确的重叠假设

\[
\mathbb E_{b,c}|A_b\cap A_c|\le2\mu^2|\Omega|
\]

下，有

\[
\left|\mathbb E_b D_E(A_b)\right|
\le\varepsilon\mu|\Omega|.
\]

`exists_density_independent_union_tolerance` 给出这个量词顺序的 discrepancy 形式；`exists_density_independent_union_regularity_tolerance` 从相对正则性出发，通过已有的绝对 discrepancy 推论得到同样结论。顶层容差先于任意后选的正数 \(\mu\)，而并测试数量可以依赖 \(\mu\)。

### 已接入实际复杂形的加面计数

`PartiteComplex.exists_top_tolerance_for_counting_step` 将上述放大接到了实际复杂形计数。设 \(R\) 给出各面上的实际关系，\(H\) 是已施加的面约束，准备加入一个正大小的面 \(e\)。假设 \(H\) 中没有面包含 \(e\)，并对每个面外顶点选择 \(b\)，记

\[
A_b=\{x:\text{把 }x\text{ 与 }b\text{ 合并后满足 }H\text{ 中的全部约束}\}.
\]

这些集合自动是实际的一次面测试。假设它们都包含在 \(\Omega\) 中，并满足同一个重叠界

\[
\mathbb E_{b,c}|A_b\cap A_c|\le2\mu^2|\Omega|.
\]

设 \(M\) 是全部面外顶点选择数，\(K_R(H)\) 表示满足 \(H\) 全部关系的实际全局顶点选择。若顶层关系 \(R_e\) 在 \(\Omega\) 上以 \(d\in[0,1]\) 为目标满足相应的 \(q\)-测试正则性，则

\[
\left||K_R(H\cup\{e\})|-d|K_R(H)|\right|
\le\varepsilon\mu|\Omega|M.
\]

等式左侧可以精确写成各实际面外纤维 discrepancy 的总和。因此先对有符号平均应用并测试放大，再乘以 \(M\)，就得到这个加入实际面约束的计数界。这里不再另行假设纤维可表示为允许测试；它由真实面限制关系证明。

其量词顺序为：从 \(\varepsilon>0\) 先选 \(\delta>0\)，随后对任意 \(\mu>0\) 选 \(q>0\)，最后才给定 \(k,I,V,R,H,e,\Omega,d\)。顶点类要求有限非空。实际扩张纤维的重叠二阶矩仍是明确输入；下一步需要对面外顶点复制两份后所得的低层复杂形计数，推出这一重叠界，再完成强嵌入的多步计数。

## 主要模块

| 内容 | 模块 |
|---|---|
| 将全部局部低层标签编码为面标签 | `HierarchyFaceEncoding` |
| 保留初始体系的统一宿主正则化及粗细密度控制 | `HierarchyFaceRegularity` |
| 将面分划写回实际多层体系，精确比较纤维 | `HierarchyFaceAbsorption` |
| 同一实际分划的坏点集与密度变化集合保持相等 | `ActualCellTransport` |
| 统一的实际宿主多层体系存在性端点 | `HierarchyHostRegularity` |
| 细化边界上的旧颜色正则性和体积预算 | `RefinedBoundaryRegularity` |
| 保留旧颜色的统一正则等分拆分 | `RefinedBoundarySplit` |
| 并测试放大与实际交集二阶矩 | `UnionAmplification` |
| 顶层误差先于低层密度的显式参数选择 | `AmplificationParameters` |
| 在明确重叠假设下的密度尺度 discrepancy | `DensityIndependentDiscrepancy` |
| 将并测试放大用于实际复杂形的加面计数 | `AmplifiedCountingStep` |

## 与最终端点之间尚待完成的步骤

本阶段的宿主构造已经输出实际兼容体系，保留任意完整初始体系，并给出统一坏体积和粗细密度保持。被替换的 \((k-1)\)-层仍需与逐层正则等分构造相结合，才能得到宿主适配的完整加强正则性引理。精确旧颜色保留与边界内精确等分不能在任意细化后直接同时继承；相应的近似等分、低层正则化和实际改动预算需要在同一构造中安排。

粗细定理的误差目前在粗分划的实际大小处取值。按照最终细体系参数给定任意误差函数的加强端点，仍需后续构造。

并测试放大及实际加面计数保留了明确的低层重叠假设。证明相关复杂形满足该假设，并把单步结论组装为完整的强嵌入计数，也是下一步工作。最终宿主到 reduced 对象的整合、论文要求的强嵌入参数顺序和完整 uniform 密度等式，尚待这些环节闭合。

### 下一步的低层重叠计数路线

下面是待形式化的连接步骤。对一个顶层面 \(e\)，保留 \(e\) 上的一份顶点，把面外的指标复制两份，并在两份上分别施加原来的全部低层约束。若 \(L_b\) 是只使用低层条件的实际纤维，这个双复杂形的赋值数应精确等于

\[
\sum_{b,c}|L_b\cap L_c|.
\]

把原低层密度乘积写成 \(p_{\rm low}=\alpha_e\mu_e\)，其中 \(\alpha_e\) 对应包含在 \(e\) 内的低层面。双复杂形的密度乘积为 \(\alpha_e\mu_e^2\)。记 \(N_e\) 为 \(e\) 上的全部赋值数，\(M\) 为面外赋值数。将已有低层计数应用到局部复杂形和双复杂形，目标是取得

\[
|\Omega_e|\ge\tfrac34\alpha_eN_e,
\qquad
\sum_{b,c}|L_b\cap L_c|
\le\tfrac54\alpha_e\mu_e^2N_eM^2.
\]

这两式会推出平均重叠至多为 \(\tfrac53\mu_e^2|\Omega_e|\)，从而满足本阶段的 \(2\mu_e^2|\Omega_e|\) 输入。残留顶层约束只会缩小实际纤维，因此低层纤维可统一控制每个顶层加面步骤。尚需证明的基础接口是局部单射类型映射下的关系与测试拉回，以及上述双复杂形的精确计数身份。

## 验证结果

本阶段新增 **11 个数学模块、1,823 行 Lean 源码、71 个公开声明**。统一验证覆盖 **332 个模块、44,996 行源码**；本轮编译 11 个新模块及更新的总入口，其余 320 个数学模块经源码及编译产物哈希核对后复用。

**1,599 项主要声明公理审计、1,607 项陈述查询和六份检查文件中的 43 个内核例全部通过，零警告。** 全部主要声明及其传递依赖通过从空环境开始的 Lean 内核重放。源码扫描没有证明空缺、自定义公理、`native_decide` 或不安全证明声明；新模块未改变资源限制或关闭 linter。统一记录见 `verification/final-summary.json`、`verification/phase21-finite-checks.json` 和 `verification/kernel-replay.json`。
