# 第十四阶段：clique 密度、分划能量与 reduced graph 提取

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

## 本阶段完成了什么

第十三阶段已经证明任意有限类大小的 reduced graph 容量上界。本阶段向原始超图一侧推进，完成三组可直接调用的证明：

1. 实际坐标测试密度推出实际无序 clique 密度，误差精确除以 `k!`。
2. 相对正则性与边数偏差之间的定量转换，以及有限加权分划的能量增量和有界次测试逼近。
3. 从实际 face labels 和 polyad fibers 构造 reduced graph；给定逐 constituent 的计数和坏质量界，证明输出密度至少为 `d-ε`。

本阶段新增 11 个数学模块、1,682 行 Lean 源码。新增结论全部包含证明，接入原有工程的统一编译、公理审计和空内核重放。

## 1. 坐标测试与无序 clique 的精确转换

对一个实际 `r`-图 `L`，`cliqueGraph L k` 的边就是所有 `k` 元 clique；`cliqueRestriction G L` 的边恰为

\[
E(G)\cap K_k(L).
\]

在每个 `r` 元坐标集上，要求元组的像是 `L` 的边，得到实际测试族 `cliqueTests L k`。已证明

\[
\operatorname{edgeCount}(G,Q_L)
=k!\,|E(G)\cap K_k(L)|,
\qquad
|\operatorname{domain}(Q_L)|\ge k!\,|K_k(L)|.
\]

因此，若 `d ≥ 0` 且 `G.TestDense (layer k r) d η`，则

\[
|E(G)\cap K_k(L)|
\ge d|K_k(L)|-\frac{\eta}{k!}|V(G)|^k.
\]

这里完整测试域允许重复元组；成边元组自动单射。重复元组只扩大测试域，所以这一步不需要再增加碰撞误差。定理还覆盖 `r=0`、`k=0` 和 `r>k`。

`CliqueDensity.density` 用上述实际无序计数定义可实现密度的上确界。对每个成员都有边的禁图族，已证明

```lean
CliqueDensity.uniformDensity_le
```

其结论是 `UniformDensity.density F ≤ CliqueDensity.density F (k-2)`。这是一个已证明的方向；本阶段没有宣称两个密度定义已经双向识别。

主要入口：`KGraph.edgeCount_cliqueTests`、`KGraph.TestDense.cliqueDense`、`KGraph.TestDense.completeLayer_cliqueDense`。

## 2. 实际相对正则性与 discrepancy

对实际有限集合 `E,B`，定义

\[
d(E\mid B)=\frac{|E\cap B|}{|B|},
\qquad
\operatorname{disc}(E,B;d)=|E\cap B|-d|B|.
\]

空集上的相对密度取零。代码证明 `d(E|B)·|B|=|E∩B|`，包括空集情形。

`RegularOn E Ω test d δ` 要求每个允许的 `B⊆Ω`，只要 `|B|≥δ|Ω|`，就有 `|d(E|B)-d|≤δ`。已经证明：

- 当 `d∈[0,1]`、`δ≥0` 时，regularity `δ` 推出所有允许测试上的 `|disc|≤δ|Ω|`。
- 当 `Ω` 非空、`δ>0` 时，所有测试上的 `|disc|≤δ²|Ω|` 推出 regularity `δ`。

`CliqueRegular` 进一步把测试族具体定义为 `q` 个实际 lower subgraphs 的 clique 集合之并，并证明展开公式、测试域包含关系及上述两种转换。`q=0`、`q=1` 和空 ambient 的情况都有精确结论；空 ambient 不被直接略去。

主要入口：`RegularOn.discrepancyOn`、`DiscrepancyOn.regularOn`、`KGraph.cliqueRegular_iff`、`KGraph.CliqueDiscrepancy.regularOn`。

## 3. 分划能量与有界次细分

设 `μ` 是有限概率权，`p:X→A` 表示分划。每个 cell 的均值使用真实的加权和除以真实质量；零质量 cell 的均值取零。记拉回到 `X` 的分划均值为 `E_p f`，能量为

\[
\mathcal E_p(f)=\sum_x\mu(x)(E_pf(x))^2.
\]

当 `q` 细分 `p` 时，已经证明精确恒等式

\[
\mathcal E_q(f)-\mathcal E_p(f)
=\sum_x\mu(x)(E_qf(x)-E_pf(x))^2.
\]

对一个测试见证 `S`，实际细分定义为 `x↦(p(x),1_S(x))`。其能量增量满足

\[
\left|\sum_x\mu(x)(f(x)-E_pf(x))1_S(x)\right|^2
\le\bigl(\mathcal E_{p\vee S}(f)-\mathcal E_p(f)\bigr)\mu(S).
\]

若见证偏差至少为 `ε`，能量至少增加 `ε²`。在 `0≤f≤1` 时，能量始终位于 `[0,1]`。因此，只要选择 `Lε²>1`，至多 `L` 次见证细分就得到一个同时逼近全部指定测试的分划，标签数至多 `|A|2^L`。

最终量词顺序为

\[
\forall\varepsilon>0\quad\exists L\quad
\forall X,A,\mu,f,p,\mathcal T\quad\exists N,q,
\]

其中 `N≤|A|2^L`，`q` 细分初始分划 `p`，并且每个 `S∈𝒯` 的加权 discrepancy 至多 `ε`。`L` 在有限空间、初始分划及测试族之前选定。

这是有限测试逼近定理。它输出一般标签分划；多层 face 分划的兼容性与等分性质仍需另行构造。

主要入口：`partitionEnergy_refinement_identity`、`splitBySet_energy_increment`、`exists_uniform_test_approximation_bound`。

## 4. 从实际 polyad 计数提取 reduced graph

`LocalVertices V X` 表示在指标集 `X` 的每个 cluster 中选择一个实际顶点。`FacePartition` 在每张 `(k-1)`-面上给出非空标签类。在一个 `k` 元指标集上，各面的标签合成 profile；同一 profile 的所有顶点赋值构成一个实际 polyad cell。

允许 ambient `Ω` 是固定 lower complex 中的 clique 测试域，而非整个 cluster 乘积。令 `H⊆Ω` 是实际宿主边，`Ω_p,H_p` 是二者在 profile `p` 内的部分。已证明

\[
\sum_p|\Omega_p|=|\Omega|,
\qquad
\sum_p|H_p|=|H|.
\]

这些求和包括空 cell。坏质量也被证明恰好等于落在不正则 polyad 中的实际 clique 数。

选取正则且 `|H_p|>τ|Ω_p|` 的 profiles 作为 reduced edges。若每个 `|Ω_p|≤B`，则

\[
|H|\le B\,\#\{\text{入选 profiles}\}
+\tau|\Omega|+\text{坏 clique 质量}.
\]

更具体地，设 `M` 是该 constituent 的完整 profile 数，假设

\[
|\Omega|\ge(1-\xi)BM,
\qquad |\Omega_p|\le(1+\eta)B,
\]
\[
|H|\ge d|\Omega|-\mathrm{err},
\qquad \mathrm{err}\le\gamma BM,
\qquad \text{坏 clique 质量}\le\beta BM.
\]

当 `0≤τ≤d`、`B>0`、`1+η>0` 时，实际构造的 reduced constituent 的密度至少为

\[
\frac{(d-\tau)(1-\xi)-\gamma-\beta}{1+\eta}.
\]

对于 `d≤1` 及非负的五项损失，代码进一步证明

\[
\frac{(d-\tau)(1-\xi)-\gamma-\beta}{1+\eta}
\ge d-(\tau+\xi+\gamma+\beta+\eta).
\]

因此，各 constituent 均满足这些界且五项损失之和至多 `ε` 时，得到实际 `(d-ε)`-dense reduced graph。最终入口是

```lean
FacePartition.regularReduced_uniformDense_of_loss_budget
```

每条入选 reduced edge 同时携带三个已证明性质：对指定测试族相对正则、实际 cell 非空、相对密度超过 `τ`。

## 5. 验证与有限边界例

本阶段核验重复元组、nullary 图、空顶点类型、零权重点、未使用标签以及不等大的实际 polyad fibers。一个具体例子取三个各有两顶点的 cluster，每张 pair 用 AND 分为两类。虽然每张 pair 的两个类都非空，八个 profile 的大小却是：

| Profile | 实际大小 |
|---|---:|
| 000 | 4 |
| 100、010、001、111 | 各 1 |
| 110、101、011 | 各 0 |

这些值由实际 `profile` 定义和顶点删除顺序推得，并由 Lean 内核核验。能量例同时直接证明两点均匀空间的一类能量为 `1/4`，按单点细分后能量为 `1/2`。

本轮统一验证的目标为 225 个模块、723 个主要声明和 731 项陈述查询；三个边界文件包含 3 项可执行检查及 30 个内核例。复用第十三阶段的 213 个数学模块前核对源码与编译文件哈希，11 个新增模块及总入口重新从源码编译。最终实际结果、时间和哈希分别记录于：

- `verification/final-summary.json`
- `verification/phase14-finite-checks.json`
- `verification/build-results.json`
- `verification/kernel-replay.json`

## 6. 下一段证明的准确位置

完整的原始超图到 reduced graph 桥仍需要交付：兼容且有界的多层 face 分划、lower-complex 计数、逐 constituent 的坏质量控制，以及 reduced embedding 到宿主嵌入的提升。当前 `PolyadRegular` 的测试族是显式参数，还需与实际 crossing clique-union 测试建立集合对应。宿主与 cluster 的映射也必须继续保留禁图的全部顶点，包括孤立点。

后续参数选择需区分 lower-layer 的误差与 top-layer 的正则性误差；top-layer 参数应先于最终分划规模选定。完成这些结论后，本阶段的有限提取结果即可接上第十三阶段的 reduced 容量上界，再与第十二阶段的随机下界合并。

参考定位：Lin–Wang–Zhou 的 [arXiv:2305.01305](https://arxiv.org/pdf/2305.01305)，第 3 节及 Theorem 1.11 的证明；本阶段的计数提取对应第 4 节 (4.3)–(4.5) 后的推导。其正则性与嵌入结论是后续待形式化部分。LSWZ 的 [arXiv:2605.15105v1](https://arxiv.org/html/2605.15105v1) Theorem 2.4 给出这条路线最终需要的 uniform 上界接口。
