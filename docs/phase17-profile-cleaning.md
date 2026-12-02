# 第十七阶段：多层 profile 的实际计数与清理

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

## 本阶段完成的连接

本阶段从实际多层标签函数出发，构造完整 profiles，证明它们对顶点赋值的精确分拆，再将上一阶段的复杂形计数用于实际 profile 体积。体积下界把坏 clique 总量转成坏 profile 比例；独立面标签的精确边缘分布则给出一套共同标签和一个同时干净的指标子集。

这些结论使用实际局部正则性和实际异常质量预算。正则性只需在非空的 lower boundaries 上给定；所需边界的非空性已经通过归纳证明。

另一方面，原稿中的单测试到多测试转换和低层误差函数选择也已完成。兼容多层分划的存在性与更强的顶层嵌入仍是后续任务。

## 1. 标签连同下层边界确定实际 cell

在每个非空指标面 \(X\)、\(|X|\le s\) 上，给实际 crossing assignments 一个标签
\[
\ell_X:\prod_{i\in X}V_i\longrightarrow [a_{|X|}].
\]
完整 profile \(p\) 在所有这些面上各选一个标签。它在 \(X\) 上确定的实际关系由满足
\[
\ell_Y(x|_Y)=p_Y
\quad\text{对每个选定的 }Y\subseteq X
\]
的赋值组成。因此关系同时记住本面标签和下层标签，并自动对限制相容。

已经证明：

- 每个实际全局赋值确定唯一 profile；所有真实 profile fibers 两两不交并覆盖全部赋值。
- 全体 fibers 的大小之和为 \(\prod_i|V_i|\)；任意实际赋值子集也有同样的精确分拆。
- profile fiber 恰好是上一阶段 `globalDomain` 的完整复杂形计数对象。
- 限制指标集与计算实际 profile 交换；局部 profile fiber 恰是原 profile 在该指标集上的实际关系。

固定一个 lower boundary，只改变本面标签时，lower domain 保持不变。各标签对应的实际 cells 两两不交，并覆盖该 lower domain。计数证明它们非空后，便能进一步证明这里恰有 \(a_{|X|}\) 个不同的实际 cells。

对应模块：`ComplexPartition`、`ComplexProfiles`、`ComplexProfileRestriction`、`ComplexBoundaryCells`。

## 2. 只对已实现的边界要求正则性

设 \(H\) 是由非空面组成的向下封闭约束族，各顶点类有限且非空，并满足
\[
0\le d_X\le1,\qquad \delta_X\ge0,\qquad
\sum_{X\in H}\delta_X<\prod_{X\in H}d_X.
\]
现在只要求：当 \(X\) 的实际 lower domain 非空时，才对它给定相应的局部 discrepancy 条件。

证明按照 \(|X|\) 归纳。处理大小为 \(n\) 的面时，先保留所有大小小于 \(n\) 的约束。它们的 discrepancy 已由归纳得到。删去其他约束使误差和减小、密度乘积增大，所以严格预算仍成立。上一阶段的计数定理给出满足这些低层约束的实际赋值，其在 \(X\) 上的限制证明 lower domain 非空；此时再调用 \(X\) 的局部条件。

由此得到所有所需 lower domains 的非空性、全部局部 discrepancy，以及真实全局计数。完整层版本将单点关系按密度 \(1\)、零 discrepancy 处理，高层则直接接受非空边界上的实际 clique-union regularity。

主要入口：

- `PartiteComplex.discrepancyOn_of_nonempty_lowerDomains`；
- `PartiteComplex.lowerDomains_nonempty_of_conditional_discrepancy`；
- `PartiteComplex.card_completeDomain_approx_product_of_conditional_clique_regularity`。

## 3. 完整 profiles 的数量、体积与实现性

在一个有 \(m\) 个指标的局部系统上，假设单点 alphabet 为 \(1\)，高层 alphabets 为正。完整 profile 数精确为
\[
L=\prod_{j=2}^{s}a_j^{\binom mj}.
\]
此式首先是有限乘积类型的实际基数恒等式；在没有正则性时，其中可以存在未实现的 profiles。

令
\[
N=\prod_i|V_i|,\qquad
E=\sum_{j=2}^{s}\binom mj\delta_j.
\]
若每个已实现的高层 cell 在其 lower domain 上对正测试数满足实际 clique-union regularity，目标密度为 \(1/a_j\)、误差为 \(\delta_j\ge0\)，且
\[
E\le\frac{\sigma}{L},\qquad \sigma<1,
\]
则每个 profile \(p\) 的真实 fiber 满足
\[
\boxed{(1-\sigma)\frac NL
\le |\operatorname{fiber}(p)|
\le (1+\sigma)\frac NL.}
\]

非空顶点类与正 alphabets 使下界严格为正。因此全部独立 profile 都有真实实现，实际 assignment-to-profile 映射满射。固定边界后的标签映射也满射，实际不同非空 cells 的数量恰为相应的 \(a_j\)。

这些结果位于 `EquitableProfileCounts.lean`。其中 `RegularCells` 明确展开上述非空 lower domain 上的实际正则性要求；平衡体积与 profile 实现性由证明导出。

## 4. 从坏 clique 质量到坏 profile 比例

对任意坏 profile 集 \(B\)，其实际坏赋值数是
\[
\sum_{p\in B}|\operatorname{fiber}(p)|.
\]
若该数量至多为 \(\eta N\)，体积下界给出
\[
\boxed{\frac{|B|}{L}\le\frac{\eta}{1-\sigma}.}
\]
有限集合的分拆是实际标签映射的原像分拆，包含不等长 fibers 的一般情形。

进一步，设实际边赋值集合的密度为 \(D\)。保留满足顶层正则性谓词、且实际相对边密度至少为 \(\tau\) 的 profiles，记其比例为 \(A\)，坏 profiles 比例为 \(b\)。当 \(\sigma,\tau\ge0\) 时，已证明原稿的损失估计
\[
D\le A+\sigma+\tau+(1+\sigma)b.
\]
因此实际坏质量预算给出
\[
A\ge D-\sigma-\tau-(1+\sigma)\frac{\eta}{1-\sigma}.
\]

`BalancedProfileMass.lean` 给出任意实际标签映射的有限计数论证；`EquitableProfileExtraction.lean` 将复杂形计数接入，消去了额外的 balanced-volume 前提。保留阈值使用“至少”，包括等号。

## 5. 一套共同面标签与同时干净的指标子集

抽样空间是所有面 alphabets 的乘积，各坐标独立且均匀。已经证明其限制到任意指标子集后，仍是该子集上的精确均匀 profile 分布。证明包括指标嵌入及保持面大小的标签类型运输。

设原指标集有 \(t\) 个元素，考察所有 \(k\)-faces。在每个 constituent 上应用上述局部计数，使用
\[
L_k=\prod_{j=2}^{s}a_j^{\binom kj},
\qquad
\sum_{j=2}^{s}\binom kj\delta_j\le\frac{\sigma}{L_k}.
\]
若 \(e\) 上的实际坏赋值数至多为
\(\eta_e\prod_{i\in e}|V_i|\)，并且
\[
\sum_e\eta_e\le\beta\binom tk,
\qquad
k\le m\le t,
\qquad
\binom mk\frac{\beta}{1-\sigma}<1,
\]
则存在一个共同的全局标签 profile \(p\) 和一个 \(m\)-指标集 \(S\)，使每个 \(e\subseteq S\)、\(|e|=k\) 的限制 profile 都避开坏集合，并有真实局部顶点实现。

这里的标签按共有面一致使用；每个 constituent 分别获得局部实现。将所需局部 cells 组合为原宿主中的整体超图嵌入，是后续更强 embedding lift 的任务。

总入口为：

`ComplexPartition.exists_clean_profile_subset_of_regularCells`。

体积、坏质量转换、精确边缘分布和指标选择都包含在这条证明链中。局部计数预算只依赖 constituent 的 \(k\)，而 \(t\) 用于总体异常预算与指标抽取。

等簇情形还有直接使用总坏计数的入口
`exists_clean_profile_subset_of_total_bad_count`。若各顶点类大小为 \(n>0\)，只需实际坏赋值总数至多为
\(\beta\binom tk n^k\)，就得到同样的清理结论；中间的逐 constituent 参数 \(\eta_e\) 由证明内部取实际坏计数除以 \(n^k\)。

## 6. 单测试到多测试及低层误差选择

对交封闭的单测试类，已从实际有限集合计数证明
\[
D(A\cup B)=D(A)+D(B)-D(A\cap B).
\]
继而对 \(q\) 个测试的并证明
\[
|D(A_1\cup\cdots\cup A_q)|
\le(2^q-1)\varepsilon|\Omega|.
\]
该估计已分别接到实际 face tests、局部 clique-union tests 和无序超图的 `CliqueRegular`。当 \(\Omega\ne\varnothing\)、\(\delta>0\) 且
\[
2^q\varepsilon\le\delta^2
\]
时，就得到所需的 \(q\)-test relative regularity。从单测试 regularity 出发时，使用 \(d\in[0,1]\)、\(\varepsilon\ge0\) 来控制小测试。

对有限层权重 \(w_j\)，明确的计数误差选择
\[
\delta_{\rm count}
=\frac{\sigma}{L(1+\sum_jw_j)}
\]
是正数，并满足
\(\sum_jw_j\delta_{\rm count}\le\sigma/L\)。
对任意正目标误差 \(\delta_j\)，再取
\[
\delta_{\rm low}
=2^{-q}\min\bigl(\{1\}\cup
  \{\min(\delta_j,\delta_j^2):j\in J\}\bigr),
\]
便同时有
\[
0<\delta_{\rm low}\le\delta_j,
\qquad
2^q\delta_{\rm low}\le\delta_j^2.
\]

这些选择已组织为输出参数向量上的函数，不要求参数函数单调。有限参数盒上的正下包络也已证明。对应模块是 `UnionDiscrepancy`、`CliqueRegularityConversion`、`LowerErrorBudget`。

## 7. 与完整 uniform 上界之间的剩余工作

本阶段完成了给定实际局部正则层级和异常质量预算后的 profile 计数、密度提取及共同标签清理。接下来需要：

1. 构造兼容的多层分划，使它在最终自身参数处满足所需低层误差函数，并满足原应用中的细分、大小与等分要求。
2. 将实际宿主的正则性、异常质量和密度信息统一接入这些 profile 定理，产生最终使用的 reduced 对象。
3. 证明更强的顶层嵌入：顶层误差先于低层密度选定，保留原稿所需的参数顺序。

数值误差函数的存在已经证明；满足这些函数的完整多层分划存在定理仍待证明。完整 uniform 密度等式继续保留为待完成项。

## 证明与核验入口

| 内容 | 新模块（位于 `SingletonTransfer/Regularity/`） |
|---|---|
| 实际多层标签与边界 cells | `ComplexPartition`、`ComplexProfiles`、`ComplexProfileRestriction`、`ComplexBoundaryCells` |
| 条件正则性与边界非空性 | `ComplexNonempty`、`CompleteConditionalCounts` |
| 实际 profile 体积与实现性 | `EquitableProfileCounts` |
| 坏质量及密度提取 | `BalancedProfileMass`、`EquitableProfileExtraction` |
| 均匀边缘分布及共同标签清理 | `ProfileSampling`、`ComplexProfileSampling`、`EquitableProfileCleaning` |
| 多测试转换及正误差函数 | `UnionDiscrepancy`、`CliqueRegularityConversion`、`LowerErrorBudget` |

逐项声明见 `docs/theorem-map.json`。构建、公理审计、陈述查询、内核例及空内核重放的统一记录见 `verification/final-summary.json` 和 `verification/kernel-replay.json`。

本阶段新增 15 个数学模块、2,234 行 Lean 源码和 145 个公开声明。统一验证涵盖 278 个模块、37,871 行源码；1,211 项主要声明的公理审计、1,219 项陈述查询和六份检查文件中的 35 个内核例全部通过，编译零警告。本轮编译 15 个新模块及更新的总入口，另外 262 个数学模块在源码及编译产物哈希核对后复用。全部主要声明及其传递依赖通过从空环境开始的 Lean 内核重放，耗时 70.102 秒。

内核例包括具有正标签数但无法实现的 profiles、固定边界上的实际不同 cells、非单调误差函数、测试并的重叠损失，以及三个指标中一个面全部为坏时的共同标签清理。最后一项同时检查逐面坏质量入口和等簇总坏计数入口。项目源码扫描未发现证明空洞、自定义公理、`native_decide` 或不安全证明声明。
