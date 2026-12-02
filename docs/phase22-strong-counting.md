# 第二十二阶段：强计数、实际重叠界与重复类型嵌入

论文：**From forbidden families to single forbidden hypergraphs**  
作者：**Heng Li, Xizhi Liu**

本阶段闭合了上一阶段留下的计数连接：两两纤维重叠界由实际低层复杂形的正则性推出，随后累积顶层加面误差，得到顶层误差先于低层密度选择的强计数定理。重复宿主类型时，另用实际碰撞计数排除重复顶点，得到具有规定类型投影的实际有限嵌入族，并保留四分之一密度乘积的数量下界。

## 1. 主结论及参数顺序

`PartiteComplex.exists_top_tolerance_for_strong_counting` 对有限指标集上的低层模式 \(L\) 和顶层面族 \(T\) 给出统一结论。\(L\) 由非空面组成、向下封闭、每个面的大小小于 \(k\)；\(T\) 中每个面的大小为 \(k>0\)，且其所有非空真子面都在 \(L\) 中。固定 \(d_*>0\) 后，参数按照下列顺序选取：

\[
(I,L,T,k,d_*)
\quad\Longrightarrow\quad \delta_{\rm top}>0
\quad\Longrightarrow\quad
\bigl(d_Y\in(0,1]\bigr)_{Y\in L}
\quad\Longrightarrow\quad \eta>0,\ Q>0.
\]

顶点类、实际关系及各顶层面的密度在这之后才给出。低层面要求在其实际低层边界上具有目标密度 \(d_Y\)、误差 \(\eta\) 的单测试正则性。顶层面要求以各自的目标密度 \(d_e\in[d_*,1]\)、误差 \(\delta_{\rm top}\) 满足 \(Q\)-测试正则性。

令 \(p=\prod_{Y\in L}d_Y\)，\(N=\prod_{i\in I}|V_i|\)。满足全部实际约束的赋值集合记为 \(K_R(L\cup T)\)。定理给出

\[
|K_R(L\cup T)|
\ge \frac12\left(\prod_{e\in T}d_e\right)pN
\ge \frac12d_*^{|T|}pN,
\]

并给出这个集合非空。顶点类可以大小不同；只要求有限非空。该有限计数结论本身不需要额外的类大小下界。所有没有出现在约束中的坐标仍参与 \(N\)，因此孤立顶点的因子完整保留。空顶层面族也包含在结论中。

主定理的假设只包含实际正则性和模式、密度条件；两两重叠、低层计数和测试可表示性均在证明中建立。

## 2. 面外复制给出实际的二阶计数

固定一个顶层面 \(e\)。保持 \(e\) 上的指标共享，把每个面外指标复制两份，分别施加原低层模式 \(L\) 的约束。实现使用实际有限指标类型 `DoubleIndex e`、两个指标嵌入及类型映射 `doubledType e`。

若 \(b,c\) 是两次面外顶点选择，\(A_b,A_c\) 是对应的面内允许赋值集合，则双复杂形的计数精确满足

\[
|K_{R^{(2)}}(L^{(2)})|
=\sum_{b,c}|A_b\cap A_c|.
\]

这来自实际赋值之间的双射。\(b=c\) 的项保留；面外没有指标或部分顶点类为空时，基本双射和基数恒等式仍然成立。后续归一化的重叠界使用有限非空顶点类。

把低层密度分为两部分：

\[
\alpha_e=\prod_{Y\in L,\,Y\subseteq e}d_Y,
\qquad
\mu_e=\prod_{Y\in L,\,Y\nsubseteq e}d_Y,
\qquad p=\alpha_e\mu_e.
\]

完全包含在 \(e\) 中的约束由两份共享，其余约束出现两次。因此双复杂形的密度乘积精确等于 \(\alpha_e\mu_e^2\)，而非 \(p^2\)。其总赋值数为 \(N_eM_e^2\)，其中 \(N_e=\prod_{i\in e}|V_i|\)，\(M_e=\prod_{i\notin e}|V_i|\)。

对应入口包括 `card_globalDomain_doubled`、`cast_card_globalDomain_doubled`、`card_doubled_assignments` 和 `prod_doubledFaces`。

## 3. 局部单射的类型映射保留正则性

复制后的类型映射通常不是全局单射，但它在每个被施加约束的面上单射。`TypeMapPullback`、`TypeMapTests` 和 `TypeMapRegularity` 证明了这种情形所需的实际对应：

- 局部赋值空间之间存在双射，关系基数保持不变；
- 拉回关系系统的实际低层边界与原边界精确对应；
- 允许的面测试经双射仍是同样数量的面测试；
- 目标密度、正则误差和测试数均保持不变。

主要入口是 `PartiteComplex.regularOn_pullbackRelations`。因此双复杂形的低层正则性直接来自原低层正则性，不需要补充复制后仍然正则的假设。这一接口也用于不同目标顶点具有相同宿主类型的情形。

## 4. 由低层正则性推出重叠界

低层密度给定后，选取

\[
\eta=\frac{p^2}{4(2|L|+1)}.
\]

`exists_uniform_lower_counting_tolerance` 证明，这个正数同时支付所有至多 \(2|L|\) 个低层约束的加性计数误差。空低层模式也适用。因为所有 \(d_Y\in[0,1]\)，完整低层乘积的平方不超过任一相关局部子乘积，也不超过双复杂形的乘积。

记 \(\Omega_e\) 为面 \(e\) 的实际低层边界。局部低层计数和双复杂形计数分别给出

\[
|\Omega_e|\ge\frac34\alpha_eN_e,
\qquad
\sum_{b,c}|A_b\cap A_c|
\le\frac54\alpha_e\mu_e^2N_eM_e^2.
\]

除以 \(M_e^2\)，再用第一式，便得到

\[
\mathbb E_{b,c}|A_b\cap A_c|
\le\frac53\mu_e^2|\Omega_e|
\le2\mu_e^2|\Omega_e|.
\]

最后一步没有引入低层密度的额外倒数。`lower_overlap_bounds_of_uniform_tolerance` 同时给出这个重叠界，以及 \(\Omega_e\) 的 \(3/4\) 下界和 \(5/4\) 上界。它直接以原关系系统的单测试低层正则性为输入。

## 5. 顶层误差先选，测试数后选

令 \(t=|T|\)。证明先取

\[
\varepsilon=\frac{d_*^t}{8(t+1)},
\qquad
\delta_{\rm top}=\frac{\varepsilon^2}{4}.
\]

这两个量只取决于固定顶层数据，且在 \(t=0\) 时仍为正。低层密度给定后，对每个顶层面选择自己的测试数 \(q_e>0\)，使

\[
\frac{\delta_{\rm top}}{q_e}
+(q_e-1)\mu_e^2\le\varepsilon\mu_e.
\]

有限个 \(q_e\) 有共同正上界 \(Q\)。`FaceTest.mono_count` 通过重复第一个测试证明正测试数的填充性质，因此 \(Q\)-测试正则性提供每个所需的 \(q_e\)-测试正则性。

每个面仍使用自己的 \(q_e\) 预算；这里只把正则性假设统一到 \(Q\)。上述标量预算并不需要在 \(Q\) 处成立。相关接口为 `exists_bounded_union_amplification_counts`、`exists_top_tolerance_for_finite_amplification` 和 `regularOn_faceTest_of_le`。

## 6. 实际顶层计数的累积

在低层模式 \(L\) 上逐次加入顶层面。已经加入的顶层约束只会缩小低层纤维，其交集平均因此不会增加。所以第四节得到的一组低层重叠界，在整个计数过程中都适用。

上一阶段的并测试放大给出每一步的实际计数误差。`card_globalDomain_union_approx_top_product_of_overlap` 将这些误差累加，得到

\[
\left||K_R(L\cup T)|-
\left(\prod_{e\in T}d_e\right)|K_R(L)|\right|
\le\sum_{e\in T}\varepsilon\mu_e|\Omega_e|M_e
\le2t\varepsilon pN.
\]

这里使用 \(|\Omega_e|\le2\alpha_eN_e\)、\(\alpha_e\mu_e=p\) 和 \(N_eM_e=N\)。另一方面，低层计数至少为 \(\frac34pN\)，且

\[
2t\varepsilon\le\frac14d_*^t
\le\frac14\prod_{e\in T}d_e.
\]

由此留下至少一半完整乘积预测。整个证明使用有符号误差的总和，最终取绝对值，和实际全局计数的恒等式一致。

## 7. 论文中的 shadow 指数

`shadowFaces F j` 是至少包含于一条 \(F\) 边中的实际 \(j\)-面；`lowerShadow F` 是所有非空真子面组成的模式。按面大小分组后，若单点密度为一，便有

\[
\prod_{Y\in\operatorname{lowerShadow}(F)}d_{|Y|}
=\prod_{j=2}^{k-1}d_j^{|\Delta_j(F)|}.
\]

`exists_top_tolerance_for_shadow_counting` 把强计数结论写成

\[
|K_R(\operatorname{lowerShadow}(F)\cup E(F))|
\ge\frac12d_*^{e(F)}
\prod_{j=2}^{k-1}d_j^{|\Delta_j(F)|}
\prod_{i\in V(F)}|V_i|.
\]

当各类的阶均为 \(m\) 时，最后一项是 \(m^{v(F)}\)，正是论文 `fc-eq:higher-general-shadow-count` 的形式。只对 shadow 中的面施加条件；孤立顶点仍保留。无边图的 lower shadow 为空，全部坐标都是自由选择。

## 8. 重复类型与实际单射嵌入

若不同目标顶点被分配到同一宿主类，先在各自的形式副本上进行上述计数，再读成实际宿主顶点。`noninjectiveTypedAssignments` 是发生实际顶点碰撞的赋值集合。

若共有 \(v\) 个目标顶点、每个宿主类有 \(m>0\) 个顶点，则

\[
|\text{发生碰撞的赋值}|
\le \binom v2 m^{v-1}.
\]

该界同时适用于所有类型映射，允许重复类型和孤立目标顶点。若已计数的实际赋值族至少有 \(cm^v\) 个，且 \(\binom v2/m<c\)，就存在无碰撞赋值。`embeddingOfTypedAssignment` 将它转换成真正的 `KGraph.Embedding`，并逐点保留规定的宿主类型。

`exists_top_tolerance_for_strong_typed_embedding` 的参数顺序为

\[
(F,L,d_*)\Longrightarrow\delta_{\rm top}
\Longrightarrow(d_Y)_{Y\in L}
\Longrightarrow\eta,Q,N_0
\Longrightarrow m\ge N_0,\text{宿主类、类型映射、实际关系和宿主超图}.
\]

这个公开端点给出实际单射嵌入的存在性。局部拉回接口负责从原宿主 cell 的正则性得到形式副本上的正则性；嵌入端点本身也允许直接给定满足条件的实际副本关系系统。

定量版本 `exists_top_tolerance_for_strong_typed_counting` 进一步给出实际的有限嵌入族 \(\mathcal E\)，其中每个嵌入都具有指定的类型投影，且

\[
|\mathcal E|\ge\frac14d_*^{e(F)}
\left(\prod_{Y\in L}d_Y\right)m^{v(F)}.
\]

它同时给出满足全部关系且无实际顶点碰撞的赋值数量下界。证明把碰撞预算限制为原强计数下界的一半，因此剩余系数为 \(1/4\)。不同实际赋值产生不同顶点映射，再由 `typedEmbeddingFamily` 得到相同数量的实际 `KGraph.Embedding`。数量下界由明确的有限集合承载。

参数顺序仍为顶层误差先于低层密度，而低层误差、共同测试数和类大小下界先于实际宿主、类型映射和关系系统。这给出了论文后续核心扩张步骤所需的正比例嵌入数量。

## 9. 模块对应与剩余工作

| 内容 | 模块 |
|---|---|
| 局部类型拉回、实际边界、面测试和同参数正则性 | `TypeMapPullback`, `TypeMapTests`, `TypeMapRegularity` |
| 双指标模式、赋值双射、实际全局计数恒等式 | `DoubledComplex`, `DoubledAssignments`, `DoubledDomains` |
| 共享与复制的密度乘积、面数上界 | `DoubledProducts` |
| 实际局部边界计数、统一低层误差预算 | `LowerDomainCounts`, `LowerCountBudgets` |
| 二阶矩归一化及由低层正则性导出的重叠界 | `OverlapFromCounts`, `LowerOverlapCounting` |
| 正测试数填充和共同有限测试上界 | `CommonFaceTestCounts` |
| 实际顶层计数累积及一半乘积下界 | `AmplifiedCountingTelescope`, `StrongTopCounting` |
| 实际 shadow 及论文中的密度指数 | `ShadowFaces`, `StrongShadowCounting` |
| 重复类型碰撞预算和实际超图嵌入 | `TypeMapCollisions`, `TypedEmbedding`, `StrongTypedEmbedding` |
| 无碰撞赋值的数量及实际有限嵌入族 | `TypedAssignmentCounts`, `StrongTypedCounting` |

强计数所需的顶层误差先于低层密度这一环节，以及重复类型下实际单射嵌入的参数顺序和正比例数量下界，已由本阶段的证明链实现。

完整 uniform 密度等式仍需宿主适配的加强正则性构造：把新产生的低层 cells 同时做成正则、近似等分的体系，处理实际顶点类细化和标签改动，并满足最终细分参数处的误差函数。随后还需把这一宿主体系接入最终 reduced 对象及已有有限上界判据。固定参数的等分体系、宿主适配的兼容体系和本阶段的强计数现在分别具备；剩余连接需要在同一个输出体系上满足这些条件。

具体声明和当前主定理状态见 `docs/theorem-map.json`。最终统一编译、公理与陈述审计、检查例和空环境内核重放记录由 `verification/final-summary.json` 及同目录阶段报告提供。

## 10. 统一验证

本阶段新增 21 个数学模块、2,678 行 Lean 源码和 151 个公开声明，其中包含一个命名的类型判等实例。论文映射收录了其余 150 项数学声明；这些引用均已逐项检查。

| 检查项 | 结果 |
|---|---|
| 工程模块与源码行数 | 353 个模块，47,677 行 |
| 本轮源码编译 | 21 个新模块及更新的总入口，共 22 个模块 |
| 经源码和编译产物哈希核对后复用 | 331 个原有数学模块 |
| 编译警告 | 0 |
| 主要声明公理审计 | 1,750 项通过 |
| 陈述查询 | 1,758 项通过 |
| 本阶段内核检查例 | 8 份文件，40 例通过 |
| 空环境内核重放 | 全部主要声明及其传递依赖通过 |
| 证明空缺、自定义公理、`native_decide`、不安全证明声明 | 均为 0 |

检查例覆盖局部拉回、双复杂形的对角项和孤立坐标、空模式、共同测试数、实际 shadow 指数及重复类型嵌入。两个具体例子分别核对：一条三元边加一个孤立点对应低层因子 \(d_2^3\) 与体积 \(m^4\)；两个孤立源顶点映入同一个二元宿主类产生至少两个不同的实际带标号嵌入。

编译环境仍为固定的 Lean 4.35.0-rc2 和原依赖版本。新增证明未提高资源限制或关闭 linter。统计及源码新鲜度记录见 `verification/phase22-audit-summary.json`、`verification/phase22-finite-checks.json` 和 `verification/kernel-replay.json`。
