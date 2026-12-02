# 第三十二阶段：固定宿主势函数、真实局部体积与三阶二择

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li、Xizhi Liu

## 1. 本阶段推进的主线

阶段 31 已从任意初始一阶划分及实际二阶宿主构造 regular、equitable、balanced 的同一个二阶层次及解码器。本阶段继续处理三阶扩展需要的局部体积、原宿主共同定义域，以及任意三阶源的真实修复或能量增量二择。

本阶段各项接口的条件仍在定理陈述中保留。特别是，一般多秩加强正则性、完整几何修复迭代、原宿主到 reduced object 的最终组装及完整 uniform 密度恒等式不在已完成结论中。

## 2. 全局平衡精确传到局部

`BalancedProfileMarginals` 的 `BalancedProfiles.restrict` 从同一个实际层次的全轮廓平衡推出任意指标子集上的局部平衡，误差仍为原来的 σ。证明使用实际 assignment cylinder 的精确计数，以及 profile restriction 的精确均匀边际分布；不额外假设局部 profile 非空或局部体积。

所需条件是每个顶点类非空、当前使用的各阶字母表为正。对二阶层次，一阶字母表为 1、二阶字母表为 M₂，所有类大小为 h 时，`RankTwoBoundaryVolumes` 给出

\[
\left| |\operatorname{fiber}(P|_X,p)|-
  \frac{h^{|X|}}{M_2^{\binom{|X|}{2}}}\right|
\le \sigma\frac{h^{|X|}}{M_2^{\binom{|X|}{2}}}.
\]

因此三元实际下边界满足

\[
(1-\sigma)\frac{h^3}{M_2^3}
\le |\Omega|\le
(1+\sigma)\frac{h^3}{M_2^3}.
\]

当 σ<1 时，各局部轮廓和三元边界均非空。统一密度下界为 `rankTwoTripleDensityFloor M₂ σ = (1-σ)/M₂³`，不再使用全局 profile 数 M₂^choose(t,2) 作为局部体积的分母。

## 3. 为同一个二阶层次准备未来字母表

`HierarchyAlphabetTransport` 证明，若 a,b 在当前秩以内逐点相等，则 `Labeling.changeAlphabet` 保留实际标签的 Fin.val，并给出 profile 等价。对应 fibres、relations、lower domains 是同一实际有限集；regularity、exact/approximate equitability、balance 都以原参数传递，并与 restriction、truncation 相容。

`RankTwoFutureAlphabet` 用 `rankThreeAlphabet M₂ M₃` 和 `Q.prepareRankThree M₃`，将阶段 31 的同一个 Q 接入任意未来的三阶颜色数 M₃。旧 pair 标签、旧解码后的颜色、初始 unary capture 均保持。这里没有重新选择一个无关的二阶前缀。

## 4. 真实三阶分割及其参数顺序

`CardinalUniformFiberColourApproximation` 先由旧颜色数 c、新颜色数 M₃、目标三阶误差 γ₃ 选择源误差 δsrc>0。随后给出秩、测试数、指标数界、体积下界，才选择统一阶数阈值 N。N 先于实际指标类型、实际顶点类和实际 fibres。

`RankThreeColourApproximation.exists_rankThree_colour_approximation_before_index_tests` 在相同量词顺序下，对 regular、balanced 的实际二阶 P 和足够正则的实际三阶源 f 构造同一个 Q，使得 Q.truncate=P。它给出新层 fibres 的精确商余数等分、全层级 regular/approximate-equitable、真实解码错误，以及仅支付新层的 balance 预算

\[
\sigma+\binom{|I|}3\gamma_3\,|\operatorname{Profile}(I,3,a)|\le\sigma'.
\]

新层实际解码编辑比例至多 2c/M₃。三阶边界体积由第 2 节的定理在内部推出。此分割入口本身仍要求源正则性；下一节的实际二择负责产生所需源。

## 5. 平均能量预算与真实源修复

`CardinalUniformFamilyRefinement` 对所有 |I|≤t 的实际指标类型统一构造真正的共同 face refinement A；A 精确细化 P.asFacePartition，并捕获原来的层次。

`CardinalUniformEnergyCostRebalance` 保留每个实际 face 和颜色的能量差，而非先要求每个能量差都小。对于颜色 j、三元面 e，记

\[
\Delta_{e,j}=E(A_e,f_j)-E(P_e,f_j)\ge0.
\]

所构造的同一个三元源 g 在 P 的真实三元边界上正则，并满足逐面的实际编辑估计

\[
\operatorname{edit}_e\le
\frac{h^3}{2}\sum_j\sqrt{\Delta_{e,j}}+\frac{cL}{2}.
\]

这里 L 是精确计入的 fine profile 数上界，阈值确保 cL≤νh³。`FamilyAverageEditBudget` 在所有实际 faces 和颜色上同时用 Cauchy–Schwarz。令 F=|Face(3,I)|=choose(|I|,3)，只要

\[
\sum_e\sum_j\Delta_{e,j}
\le\left(\frac\nu{c+1}\right)^2F,
\]

便有

\[
\sum_e\operatorname{edit}_e\le\nu Fh^3.
\]

此处没有以最大单面能量差代替平均能量差。相应高增量分支保留严格相反的不等式，其 witness 是实际构造并满足 weak regularity 的同一个 A。所有 source、energy 和 edits 都针对同一个原始三元源。

最终总入口为

```lean
ComplexPartition.exists_rankThree_extension_or_average_energy_increment
```

它接受任意实际三元源 f 和同一 regular、balanced 二阶 P，构造同一个有界 A；不要求调用者预先给出正则源、小能量差或三阶层次。低增量分支返回实际 g、R、decode，并同时保留：

- g 在 P 的真实非空边界上、按其自身实际密度的 δsrc 正则性；
- R.truncate=P，R 的正则性、近等分、指定 σ′ 平衡及新层精确商余大小；
- `EquitableCells P → EquitableCells R`；
- 原始 f 到最终 decode(R) 的真实总编辑数至多 (ν+2c/M₃)Fh³。

返回的 g 就是小增量分支实际修复的源，R 就是随后以该 g 构造的扩展。原源 f→g 的 νFh³ 是对全部三元面的总预算，并未加强成每个面的 νh³。输出 σ′ 需满足显式新层 balance 预算；若另选 σ′<1，则可由已证明的 `BalancedProfiles.fiber_nonempty` 得到每个完整 profile 非空。定理没有无条件断言 σ′<1。

量词顺序为：总入口先固定 c、M₃、γ₃ 与 ν>0，并调用只依赖 c、M₃、γ₃ 的分割定理选 δsrc；再给出下层字母表 a、误差函数 δ、σ<1，选 δraw；随后给 q、指标数界 t，选数值 T、N；最后才输入实际 I、类大小 n≥N、V、满足显式预算的 σ′、P、f。

## 6. 子类源延伸到整个原宿主

`InjectiveSourceExtension` 对任意实际注入 ι:Y↪X 证明：将子域源 g 沿 ι 延伸，并在像外保留 H，则

\[
\{x:H(x)\ne H'(x)\}=\iota\bigl(\{y:H(\iota y)\ne g(y)\}\bigr).
\]

这是有限集相等，进而编辑数精确相等。`HostSourceExtension` 将 Y 实例化为所有 child-crossing face assignments 的 sigma 类型，将 ι 实例化为其实际 unordered host vertex set。联合顶点注入保证这个映射在不同子面之间仍然单射，包括同父不同子类的情况。

`HostRankTwoFullDomain.exists_host_rankTwo_full_domain_before_errors` 继承阶段 31 的全部同一 Q、decode、blocks、量词顺序，并给出真正定义于原顶点有限集上的 H'。它在 child-crossing pairs 上逐点等于原 decoder，在其他集合上逐点等于 H。若原顶点数 N=mn、保留顶点数 R，则

\[
\frac{2E}{R^2}\le\nu+\frac nR,
\qquad R\le N
\quad\Longrightarrow\quad
\frac{2E}{N^2}\le\nu+\frac1m.
\]

E 现在是 H 与 H' 在整个原有限集域上的全部改色数；由于像外精确保留，所有变化仍只发生在真实二元 child-crossing sets。没有为同子类集合或 discarded 集合宣称正则性，也没有把不同分母的 discard 估计直接相加。

## 7. 固定原宿主的势函数

对原顶点集 A、N=|A|，`HostEdgeWeight` 定义

\[
\mu(E)=\begin{cases}k!/N^k,&|E|=k,\\0,&|E|\ne k.\end{cases}
\]

这是定义在所有原顶点有限集上的固定非负权重，总质量为 k! choose(N,k)/N^k≤1。它不会随着后续子类系统改变，也没有错误地使用 2^N 作为归一化分母。

`WeightedColourEnergy` 定义

\[
\mathcal E_\mu(p,f)=\sum_{j=1}^c E_\mu(p,1_{f=j}).
\]

对所有实际分区 p，有 0≤𝓔≤c。源变化的能量代价至多 4 倍实际改色质量，没有额外颜色数因子；分区解码误差的代价至多 2c 倍实际错误质量。

`InjectedPartitionEnergy` 构造 `patchPartition`：注入像内使用新标签，像外保留旧标签，并用和类型区分两部分。共同 decoder 和实际错误集合在定义上相容。若将像外压成一个 exceptional 标签，则另付其真实 μ 质量。

`JointDecodedPartitionEnergy` 进一步将旧分区标签和源颜色联合解码。两个投影的错误都包含在同一个联合错误事件内，代价为 (2c+4) 倍联合错误质量。`HostPartitionEnergy` 用实际 unordered assignment embedding 及上述 μ 实例化该不等式；归一化为 k!·实际错误数/N^k。

联合解码接口是同秩源上的结果。不能把三元 source/profile 直接当作二元 source 交给阶段 31 的构造。真正多秩迭代仍需兼容的各下层 decoder。

## 8. 固定域状态与有限停止

`FixedHostPatchStabilization` 的 `FixedHostState` 使用数值字母表、固定 X 上的实际 partition 和 source。`patch` 将旧 a 个标签和新 b 个标签编码为 Fin(a+b)，保持实际分区。`step_patch` 从实际注入误差预算产生 Step；Step.energy_le 由已证明的 weighted decoder/source 不等式推出，不以能量不等式为前提。

`exists_bounded_fixed_host_stable_step` 对有界的一步构造产生从初始状态可达的停止三元组，保留 invariant、specification、数值大小界和小 raw gain。容量 c 与后来子类数和分区字母数无关。

这个停止定理仍明确要求具体几何构造提供 hstep。它允许 changing child domains，但没有自动证明每一步都会保留完整 regular/equitable/balanced 层次及共同 decoder。

## 9. 三阶增量的统一正下界

本节记 t=|I| 为实际 child 类数，因此 F=choose(t,3)，真实保留量为 th；这里的 t 与上一节定理中预先给定的索引数量上界区分使用。

`TripleHostMassBudget` 对 t≥3 证明 sharp 数值界

\[
6\binom t3\ge\frac29t^3.
\]

由真实保留量 th≥(1−ρ)N 得到

\[
6\binom t3(h/N)^3\ge\frac29(1-\rho)^3.
\]

因此 average family gap>δ²choose(t,3) 在转换为固定宿主势函数后产生严格增量

\[
\delta^2\frac29(1-\rho)^3,
\]

该常数不随子类数 t 增大而衰减。`PartitionEnergyTransport`、`SigmaPartitionEnergy` 和 `HostEnergyIncrement` 已证明所需的真实能量恒等式：

\[
\mathcal E_\mu(\operatorname{patch}(Q),H)
-\mathcal E_\mu(\operatorname{patch}(P),H)
=\frac{k!h^k}{N^k}\bigl(E_{\rm family}(Q,H)-E_{\rm family}(P,H)\bigr).
\]

两边保留同一个实际源 H、同一个像外分区 p，并在像内标签中保留真实 child-face 索引。因此像外贡献精确抵消，像内 sigma 能量精确分解成各 face 能量，没有额外面数、颜色数或丢弃项。该恒等式本身不需要预设正则性或能量比较。

`HostTripleEnergyIncrement.partitionColourEnergy_host_triple_gain_of_hierarchy_gap` 已将恒等式与上述质量界合成真实增量定理：从同一 P、A、原宿主 H 的实际平均 gap 得到

\[
\mathcal E_\mu(\operatorname{patchHierarchy}(P),H)
+\delta^2\frac29(1-\rho)^3
<\mathcal E_\mu(\operatorname{patchFaces}(A),H).
\]

两端共享实际注入、H 及像外标签 p；旧端点就是 P 的真实 hierarchy-profile patch。将总二择的高增量分支接入时，取 δ=ν/(c+1)。在至少三个非空等大 child classes、正的原宿主阶数、真实保留量及 ρ<1 下，得到与 child 数量无关的严格正增量。后续迭代仍必须维护当前状态确实等于该 patch 的表示不变量，不能将像外参数 p 的能量当作整个旧状态能量。

## 10. 下层错误影响上层的真实质量

`HostSubfaceEditMass` 对实际 (k−1)-图 D 构造其 k-元 coface union，证明 unordered 上层错误数≤|D|N。用同一原顶点分母归一化得到

\[
\frac{k!\,|\operatorname{cofaces}(D)|}{N^k}
\le k\frac{(k-1)!\,|D|}{N^{k-1}}.
\]

三阶情形中，真实 pair 错误造成的 triple 污染质量至多为 pair 归一化错误质量的 3 倍。它不包含子类数、标签数或逆边界体积因子。这是一项真实计数账本；完整层次共同 decoder 仍需在构造中给出。

## 11. 一般秩的真实编辑归一化

`NormalizedRankSourceEdits` 将阶段 31 的二阶估计推广到任意 k，保留真实父碰撞系数 choose(k,2)：

\[
\frac{k!E}{R^k}\le
\nu_0\left(\frac{mn}{R}\right)^k
+\binom k2\frac nR+\beta.
\]

它使用实际联合注入，旧源错误没有 child-face 重数。`RetainedRankEditBudget` 证明取 ν₀=ν(1−ρ)^k/2、β≤ν/2 即可支付保留域归一化变化。此一般计数工具不代表任意秩的正则层次已经构造完成。

## 12. 后续真正需要闭合的内容

下一步必须把实际三阶二择、跨顶点系统的层次修复、共同 decoder 和数值界放到同一个几何状态中，证明它满足固定宿主停止定理的 hstep 与 invariant。具体而言，需从高增量的实际 A 构造下一份正则、等分、平衡 pair hierarchy，证明其实际 triple-profile 错误由已计数的 pair-error coface closure、碰撞及丢弃异常覆盖，并使共同域上的修复能量损失小于已经取得的严格增量。还需维护 patch 表示与累计丢弃量，并在实际多秩构造内闭合依赖最终完整字母表向量的误差安排。

完成该几何循环后，仍须接原宿主 top-irregular mass、最终 reduced extraction、strong counting 和 repeated-type embedding，才能完成一般 uniform 密度恒等式。普通 Theorem 1.1 和直接余度数 Theorem 4.25 的既有完成状态保持不变。

此外，还须把三阶构造扩展为所有所需秩的兼容归纳；一般多秩工作的剩余部分包含实际构造及其共同 decoder，并非只剩数值误差安排。

## 13. 本轮验证

本阶段新增 **32 个数学模块、3,773 行 Lean 源码、139 个定理、21 个定义和 1 个结构**，共 161 项公开主声明。统一验证覆盖 **499 个模块、69,040 行源码、2,538 项主要声明公理审计和 2,546 项陈述查询**，编译零警告。统一构建从源码编译全部新模块与总入口（33 个模块），复用 466 个源码与产物哈希匹配的基线数学模块；基线数学源码全部不变。全部主要声明及完整传递依赖通过独立空环境内核重放（77.300 秒）。允许公理仅为 Classical.choice、Quot.sound、propext；证明空缺、自定义公理、native_decide 和不安全声明均为零。新模块使用固定 Lean 4.35.0-rc2、固定 mathlib、默认 heartbeats 和 -j1。本轮未另增有限例检查。完整验证及语义审查见 verification/phase32-audit-summary.json 与 verification/phase32-semantic-review.json。
