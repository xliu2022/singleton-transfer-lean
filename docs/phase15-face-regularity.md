# 第十五阶段：共享面细分与实际宿主的顶层正则性

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

## 本阶段的结论

给定 \(k\ge3\)、cluster 数 \(m\)、测试数 \(q\) 和误差 \(\delta>0\)，存在仅依赖这些参数的正整数 \(t\)。对任意有限非空顶点类 \(V_1,\ldots,V_m\) 以及它们的不交并上的实际 \(k\)-图 \(G\)，可以同时分划所有 \((k-1)\)-组 clusters 上的 crossing faces，使每个 face 分划至多有 \(t\) 个非空类，并且对每个 \(e\in\binom{[m]}k\)，

\[
\sum_{\substack{p\text{ 是 }e\text{ 的 profile}\\
G\text{ 在 }p\text{ 上不 }(q,\delta)\text{-正则}}}
\left|K_k(P_{e,p})\right|
<\delta\prod_{i\in e}|V_i|.
\]

这里 \(P_{e,p}\) 是由该 profile 的实际面类组成的 \((k-1)\)-图；正则性用其真实 lower subgraphs 的 clique 集合之并测试，中心密度就是 \(G\) 在 \(K_k(P_{e,p})\) 上的实际密度。所有 constituents 使用同一个分划。

总入口位于 `SingletonTransfer/Regularity/HostFaceRegularity.lean`：

- `exists_host_face_regularity_bound_counts`：使用已有 `irregularMass` 的计数版本；
- `exists_host_face_regularity_bound_clique_counts`：直接写成实际坏 clique 数量之和；
- `exists_host_face_regularity_bound`：除以完整 cluster 乘积大小后的质量版本。

以上声明位于 `SingletonTransfer.Regularity.FacePartition` 命名空间。

## 1. 从赋值到实际无序超图

`LocalVertices V X` 表示给选定的每个 cluster 选择一个顶点。`LocalVertices.toEdge` 将它变成完整顶点类型 `Sigma V` 中的无序顶点集。已证明这个映射单射、像恰是 cluster 支持恰为 \(X\) 的 crossing 集合，并且保持限制到子面的操作。孤立顶点保留在整个顶点类型中。

`partiteGraph` 根据各 face 上的实际关系构造无序超图。`partiteGraph_isClique_iff`、`image_cliqueDomain` 和 `card_crossingCliques` 将局部的 clique 条件及数量与实际图对应起来。这里每个 crossing 无序集恰有一个局部赋值，因此不需要额外的 \(k!\) 因子。

测试对应是双向的：既把局部 face relations 变成实际 lower subgraphs，也能从任意实际 lower subgraph 取回局部关系。`isCliqueUnion_iff_image` 和 `partite_regularity_iff` 因此保持相同的测试数、密度和误差。

在顶层 \(k\ge3\) 时，下层 uniformity 至少为 \(2\)。已证明相关 cliques 自动 crossing，并恰好覆盖所选 clusters。由此 `faceRegular_iff_cliqueRegular` 把本轮细分使用的 `FaceTest` 与原有 `KGraph.CliqueRegular` 精确等同。`host_cell_relativeDensity` 同时等同两种表示下的实际密度。

## 2. 细分实际面类

`FacePartition.Refines` 要求每张面的旧标签由新标签决定。对给定的 face tests，`refineWitnesses` 在每个旧标签内记录测试集合的成员位，再只保留实际出现的标签。

这种构造有三个作用：

1. 保持每个面类非空，不引入未使用的标签；
2. 让测试及它与任一旧 polyad 的交集在新 profile 分划中可测；
3. 给出明确大小界：记录 \(q\) 个测试时，每张面至多由 \(s\) 个类变成 \(s2^q\) 个类。

`refineWitnessFamily` 同时记录一族 witnesses。若一个 constituent 的 profiles 至多有 \(s^k\) 个，对每个坏 profile 选择至多 \(q\) 个测试，则共同细分的每张面至多有

\[
s\,2^{q s^k}
\]

个非空类。见证可由任意实际 clique-union failure 给出；`FaceRefinementCliqueTests` 与 `PolyadClique` 已证明相应对应关系。

## 3. 坏质量给出 \(\delta^4\) 能量增长

对一个 constituent，在均匀概率空间上记旧分划的条件平均为 \(E_Pf\)，其中 \(f\) 是实际宿主边的指示函数。每个坏 cell \(a\) 提供一个包含在该 cell 内的 witness \(S_a\)。记

\[
B=\sum_{a\text{ 坏}}\mu(\text{cell}_a),\qquad
M=\sum_{a\text{ 坏}}\mu(S_a),\qquad
D_a=\langle f-E_Pf,1_{S_a}\rangle.
\]

从实际相对密度的失败已经证明

\[
M\ge\delta B,\qquad \sum_a|D_a|\ge\delta M.
\]

不同 cell 中的偏差可能有相反符号。证明按 \(D_a\) 的符号给每个 witness 指示函数乘以 \(\pm1\)。这些 witnesses 支撑互不相交，因此组合函数的平方范数精确等于 \(M\)，内积精确等于 \(\sum_a|D_a|\)。条件平均的能量恒等式和 Cauchy–Schwarz 给出

\[
\left(\sum_a|D_a|\right)^2
\le (\mathcal E(Q)-\mathcal E(P))M.
\]

当 \(M>0\) 时，能量增量至少为 \(\delta^2M\ge\delta^3B\)。零质量情形在通用引理中单独处理。若 \(B\ge\delta\)，就得到

\[
\mathcal E(Q)\ge\mathcal E(P)+\delta^4.
\]

对应入口是 `cell_witness_energy_increment_of_mass` 和 `FacePartition.exists_regularity_step`。这一步使用实际 face refinement，没有把 witness 可测性作为额外假设留给最后的存在定理。

## 4. 同时控制所有 constituents，并先选定大小界

一次共同面细分使所有 constituents 的能量都不下降。将它们的能量相加，总和介于 \(0\) 与 \(\binom mk\) 之间。只要当前仍有一个 constituent 的坏质量至少为 \(\delta\)，就细分它的 witnesses，使总能量至少增加 \(\delta^4\)。

证明每轮重新检查所有 constituents；它不需要假定此前正则的 constituent 在进一步细分后仍正则。

从每张面只有一个类的分划开始，选取

\[
L>\frac{\binom mk}{\delta^4},\qquad
b_0=1,\qquad b_{n+1}=b_n2^{q b_n^k},\qquad t=b_L.
\]

经过至多 \(L\) 步就得到同一个合格分划。上式在选择顶点类及宿主之前已确定，Lean 声明中的量词顺序也是

\[
\exists t>0\quad\forall (V_i),G\quad\exists P\quad\forall e.
\]

`exists_bounded_simultaneous_face_regularity` 给出从任意初始分划出发的版本；`exists_face_regularity_bound` 从单类分划得到统一界；`HostFaceRegularity` 将其转成实际无序超图的结论。

## 5. 清理与 transversal 选择

`Cleaning.sum_subsetWeight` 通过双计数证明：对所有 \(m\)-元指标子集取平均时，每个 \(k\)-face 被数到同样的次数。由此得到，若非负坏权重的总体预算足够小，可以选出一个实际 \(m\)-元指标集，使其中每个 constituent 的坏权重都低于阈值。

`CleaningTransversals` 将这个结论与实际乘积概率权结合。给定已成立的期望预算，得到一个正概率的真实 transversal 和一个真实指标子集，同时满足所有逐 constituent 的界。后续 lower-complex 计数将用于提供论文应用中所需的具体期望预算。

## 模块与证明接口

| 内容 | 文件（均位于 `SingletonTransfer/Regularity/`） |
|---|---|
| 实际 crossing 集合、clique、测试与正则性 | `PartiteBasic`、`PartiteClique`、`PartiteTests`、`PartiteRegularity`、`PartiteSupport` |
| 共享面细分及 witness 可测性 | `FaceRefinement`、`FaceRefinementEnergy`、`FaceRefinementFamily`、`FaceRefinementCliqueTests` |
| 有符号 witnesses 与实际均匀 cell 计算 | `CellEnergy`、`UniformCells` |
| 单步增量与单 constituent 的有界迭代 | `FaceRegularityStep`、`FaceRegularityBound`、`FaceRegularity` |
| 同一个分划与统一大小界 | `SimultaneousFaceRegularity`、`TrivialPartition`、`FaceRegularityExistence` |
| 实际 polyad 下层图及宿主存在定理 | `PolyadClique`、`HostFaceRegularity` |
| 加权指标清理与 transversal | `Cleaning`、`CleaningTransversals` |

## 检查与适用范围

本阶段新增 21 个数学模块、2,865 行 Lean 源码。当前统一构建涵盖 246 个模块：本轮从源码编译 21 个新模块及总入口，复用 224 个源码与编译文件哈希均已核验的历史数学模块。920 个主要声明通过公理依赖审计，928 项陈述查询通过；编译与检查均为零警告。

五份 `Phase15*Checks.lean` 提供共 29 个内核例，覆盖：下层 uniformity 为 \(1\) 时 crossing 限制的必要性；空指标集和空 cluster；大小为 \(1,2,3\) 的异质 clusters；零测试数；重复测试的标签压缩；正负偏差抵消；零质量 cell；以及实际清理与统一量词实例。

本阶段得到的是给定 clusters 上、固定 \(q\) 的顶层相对正则分划。它控制坏 polyads 的实际 clique 总量；各个 polyad 的大小可以不同。后续要完成 lower layers 的正则性和 clique 计数，才能将这些加权估计接到 reduced graph 的无权密度估计及宿主嵌入。

完整多层正则性还需要允许测试数和较低层误差依赖最终分划参数。当前先固定 \(q\)、再输出 \(t\) 的定理不能直接改写成 \(q=r(t)\)。这部分参数选择和 embedding lift 是后续证明的具体任务。

全部 920 个审计目标及其完整传递依赖已经导出，并通过空 Lean 内核重放（62.459 秒）。主要声明仅依赖标准的 `propext`、`Classical.choice`、`Quot.sound`。全部数学源码及本阶段检查源码均已扫描，无 `sorry`、`admit`、自设公理、`native_decide` 或 `unsafe`。

统一构建、公理审计、陈述审计和空内核重放记录保存在 `verification/`；本阶段统计见 `phase15-audit-summary.json` 与 `final-summary.json`。
