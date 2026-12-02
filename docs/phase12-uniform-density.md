# From forbidden families to single forbidden hypergraphs

作者：Heng Li, Xizhi Liu  
第十二阶段：真实 uniform 密度、随机面着色下界与单图 palette 容量

本阶段把第十一阶段的面着色实现接入实际的 uniform 密度定义，并完成两条相接的证明链。第一条从独立随机面着色出发，证明 deficient face-palette 容量是实际 uniform Turán 密度的下界。第二条从原禁图族出发，计算一个具体有限图，证明该单图的 deficient face-palette 容量恰好等于原根类容量及其多项式公式。

| 本阶段结果 | 状态 |
|---|---|
| 用真实测试域、真实有序边数定义 `UniformDensity.density` | 已完成 |
| 对所有测试同时成立的随机面着色下界 | 已完成并编译通过 |
| 可计算的单图输出及全部顺序下的根类排斥 | 已完成并编译通过 |
| 单图 deficient 容量 = 原根类容量 = 输入 deficient 容量的多项式 | 已完成并编译通过 |
| 输出单图的实际 uniform 密度下界 | 已完成并编译通过 |
| LSWZ 的密度到 palette 容量上界，以及完整 uniform 密度等式 | 尚未形式化 |

## 1. 密度现在由实际超图定义

`TestSystem k` 是坐标集合的有限族。给每个测试坐标集 \(U\) 指定一个关系 \(Q_U\subseteq V^U\)，`TestSystem.domain` 得到

\[
K(Q)=\{x\in V^k: x|_U\in Q_U\text{ 对每个 }U\text{ 成立}\}.
\]

这里保留坐标重复的元组。`TestSystem.edgeCount G S Q` 则只计数其中底层集合为 \(G\) 的真实边的元组，因此边数只来自单射元组。`KGraph.TestDense G S d η` 表达

\[
e_G(Q)\ge d|K(Q)|-\eta |V|^k
\quad\text{对每组测试关系 }Q\text{ 成立}.
\]

`TestDensity.realizable` 要求：对每个正误差和每个最小规模，都存在更大的实际 \(\mathcal F\)-free 有限图满足上述不等式。`UniformDensity.density` 取 \(S=\binom{[k]}{k-2}\)，再对所有可实现的 \(d\in[0,1]\) 取上确界。这与原稿 `fu-sec:transfer` 中的 \(\mathcal L_k\) 测试定义对应。

基本接口还证明了测试支持的单调性、无测试时的全域计数，以及 uniform 密度不超过 ordinary 密度。它们都直接使用实际图与嵌入；密度定义中没有把 palette 容量作为前提或定义值。

## 2. 随机面着色下界已经闭合

这一部分对应原稿 `fu-eq:uniform-interface` 后的随机构造证明。取有限 palette \(P\) 及概率权重 \(w\)，记 \(d=\Lambda_P(w)\)。独立地给 \([n]\) 的全部无序 \((k-1)\)-面着色，按权重 \(w\) 取值。`P.graphOfFaceColours χ` 保留且只保留那些按顶点递增顺序逐个删点后，面颜色元组属于 \(P\) 的 \(k\)-集。

这允许非对称 palette。颜色元组的坐标始终取自边的顶点删除顺序，图的边本身仍然是无序集合。

### 2.1 避免禁图与精确期望

`graphOfFaceColours_freeFamily` 证明：若 \(P\) 对全部输入图的全部顶点顺序 deficient，则每个生成图都避免 \(\mathcal F\)。若宿主中有一个输入图副本，把宿主顺序沿实际单射嵌入拉回，就得到一个被 deficiency 排除的面着色。整个源顶点集参与嵌入，孤立点保留。

一条 \(k\)-边的 \(k\) 个删除面彼此不同，因此其颜色独立。`sum_faceColour_edge_weight_eq` 分别处理单射与非单射元组：前者成边概率为 \(d\)，后者为零。`mean_faceColour_edgeCount` 因而给出精确等式

\[
\mathbb E e_{G_\chi}(Q)
=d\,|K(Q)\cap\operatorname{Inj}([k],[n])|.
\]

`mean_faceColour_edgeCount_lower` 再用重复坐标的计数界得到

\[
\mathbb E e_{G_\chi}(Q)
\ge d|K(Q)|-\frac{\binom{k}{2}}{n}n^k.
\]

### 2.2 一张面能改变多少有序边

改变一个 \((k-1)\)-面的颜色，只会影响包含这张面的边。`KGraph.cofaceGraph` 构造所有这种一顶点扩张，证明其无序边数至多 \(n\)，有序边元组数至多 \(k!n\)。`faceColours_edgeCount_bounded_difference` 将这个界应用到每个实际测试域：

\[
|e_{G_\chi}(Q)-e_{G_{\chi'}}(Q)|\le k!n
\]

只要 \(\chi,\chi'\) 在至多一张面上不同。

### 2.3 浓度与所有测试的同时控制

`Probability.productWeight` 是实际有限乘积概率测度。`bounded_differences_lower_tail_pi` 把已经证明的 McDiarmid 不等式应用到它的坐标函数；独立性由乘积测度提供。取偏差 \(\varepsilon n^k/2\)，`faceColour_edgeCount_lower_tail` 得到

\[
\Pr\!\left(e_{G_\chi}(Q)-\mathbb E e_{G_\chi}(Q)
\le-\frac{\varepsilon n^k}{2}\right)
\le
\exp\!\left(-\frac{\varepsilon^2}{2(k!)^2}n^{k-1}\right).
\]

`TestSystem.card_relations_completeLayer` 精确计算所有测试关系族的数量为

\[
2^{\binom{k}{k-2}n^{k-2}}.
\]

`FaceSamplingBounds.exists_large_size` 选出任意给定规模以上的 \(n\)，使重复坐标误差至多 \(\varepsilon n^k/2\)，并使上述尾概率乘以真实测试数小于一。有限 union bound 随后选出一个同时通过全部测试的着色。结论 `exists_large_faceColour_testDense` 对每个 \(\varepsilon>0\) 和每个最小规模成立。

对权重、再对 deficient palettes 取上确界，`UniformDensity.deficientCapacity_le_density` 完成

\[
\operatorname{deficientCapacity}(\mathcal A_{\mathcal F})
\le \pi_{\mathcal L_k}(\mathcal F).
\]

该下界定理只需 \(k\ge2\)、每个输入图有限且有边；随机实现定理本身直接适用于任意 deficient palette 的概率权重。

## 3. 从输入族计算一个实际单图

这一条证明链使用已有的有限 guarded catalogue、乘积障碍和有效面着色实现，对应原稿 `fu-eq:product-obstruction`、`fu-lem:face-compiler` 及随后单图构造。

`Palette/EncodedCatalogue.lean` 为 catalogue、guard 选择及其依赖乘积颜色建立显式 `Encodable` 实例。`encodedProduct` 使用可计算的 `Encodable.fintypeEquivFin` 把整个乘积颜色集双射编码为 `Fin m`，得到 `FinitePalette`。`toEncodedProduct` 和 `fromEncodedProduct` 是两个方向的实际同态，`encodedProduct_lagrangian` 证明它们保留 Lagrangian。编码保留全部颜色，包括不出现在允许元组中的颜色。

随后 `UniformPaletteTransfer.graph` 把这个 palette 交给第十一阶段的有效面着色编译器。输出为

\[
H:\ \texttt{KGraph k (Fin (order ...))}.
\]

它与 `order` 都是普通可计算定义。存在性证明在内部保证有限搜索终止；输入者无需另给搜索成功、Ramsey 或密度刻画假设。其性质为：

- \(H\) 有边，并具有原乘积 palette 的面着色。
- \(H\) 的每个根／数据面标签产生根重复，或者产生一个输入图的全数据副本。
- 每个原根类 palette \(T\in\mathscr C_q\) 都不能在任何顶点顺序下给 \(H\) 面着色。
- 每个 \(\lambda(P)>\beta\) 的有限 palette 都能在构造出的顶点顺序下给 \(H\) 面着色，其中 \(\beta\) 是原根类容量。

### 参数保持原来的阈值

在 uniform 分支中，palette 的颜色数来自全部 \((k-1)\)-面。对输入族定义

\[
h_{\mathrm{face}}
=\max_{F\in\mathcal F}\binom{|V(F)|}{k-1}.
\]

`colourBound` 的可执行定义先取 \(\max(k,h_{\mathrm{face}})\)。非空输入族的每个图有边，因而 \(k\le h_{\mathrm{face}}\)；`colourBound_eq_sup` 证明这两个界相等。`computedThreshold_eq_original` 进一步证明可执行阈值恰好是原选择参数 \(Q(k,h_{\mathrm{face}})\)。因此 `effectiveGraph` 只要求 \(k\ge3\) 和原来的 \(q\ge Q(k,h_{\mathrm{face}})\)，没有放大阈值。孤立点通过 \(|V(F)|\)、全体 face colours 和全部顶点顺序参与这一计算。

## 4. 无条件的单图容量等式

记

\[
\alpha=\operatorname{deficientCapacity}(\mathcal A_{\mathcal F}),
\qquad
\beta=\operatorname{rootClassCapacity}(\mathcal A_{\mathcal F},q).
\]

对上节构造的同一个图 \(H\)，`deficientCapacity_graph_eq_rootClassCapacity` 证明

\[
\operatorname{deficientCapacity}(\mathcal A_{\{H\}})=\beta.
\]

两个方向分别来自实际着色性质。每个原根类 palette 都排斥 \(H\) 的全部顺序，因此其 Lagrangian 不超过单图 deficient 容量，得到 \(\beta\le\operatorname{deficientCapacity}(\mathcal A_{\{H\}})\)。反过来，若一个 palette 的 Lagrangian 大于 \(\beta\)，它就能给构造顺序下的 \(H\) 着色，不能属于单图 deficient 类。这给出反向不等式。

再使用已经证明的 `rootClassCapacity_eq_phi`，得到

\[
\boxed{
\operatorname{deficientCapacity}(\mathcal A_{\{H\}})
=\operatorname{rootClassCapacity}(\mathcal A_{\mathcal F},q)
=\Phi_{q,k}(\alpha).
}
\]

自动参数版本分别是 `deficientCapacity_effectiveGraph_eq_rootClassCapacity` 和 `deficientCapacity_effectiveGraph_eq_phi`。`effective_uniform_palette_transfer` 汇总同一实际输出图的结构、着色和多项式容量性质。

结合第 2 节已经完成的随机下界，`phi_deficientCapacity_le_density_effectiveGraph` 还给出实际密度结论

\[
\Phi_{q,k}\!\left(\operatorname{deficientCapacity}(\mathcal A_{\mathcal F})\right)
\le \pi_{\mathcal L_k}(H).
\]

这个式子中的输入参数目前仍是 \(\mathcal A_{\mathcal F}\) 的 deficient 容量。

## 5. 完整 uniform 等式还缺哪一步

原稿 `fu-eq:uniform-interface` 的另一个方向是

\[
\pi_{\mathcal L_k}(\mathcal F)
\le\operatorname{deficientCapacity}(\mathcal A_{\mathcal F}).
\]

原稿在这里使用 Lin–Sun–Wang–Zhou 的 Theorem 1.4。其实际上界路线经过 reduced hypergraphs 的刻画及保持密度的收缩；参见该文 §2，特别是 Theorem 2.4 和 Lemma 2.6。[1] 本工程尚未把这条上界链形式化，也没有把它作为公理添加。

将来对输入族和输出单图都完成该上界后，才可以把第 4 节容量恒等式两端替换为实际 uniform 密度，得到原稿的完整主结论

\[
\pi_{\mathcal L_k}(H)
=\Phi_{q,k}\!\left(\pi_{\mathcal L_k}(\mathcal F)\right).
\]

目前已经完成的是其有限构造、精确 palette 容量等式和独立的实际密度下界。

## 6. 原稿与 Lean 接口

下表的名称位于 `SingletonTransfer` 命名空间。

| 原稿中的步骤 | 关键 Lean 接口 |
|---|---|
| 坐标测试与 \(\mathcal L_k\) 密度 | `TestSystem.domain`、`KGraph.TestDense`、`UniformDensity.density` |
| `fu-eq:uniform-interface` 的随机下界 | `UniformDensity.weightedValue_realizable_of_deficient`、`deficientCapacity_le_density` |
| 随机着色期望与碰撞校正 | `Palette.mean_faceColour_edgeCount`、`mean_faceColour_edgeCount_lower` |
| 单个面颜色的影响 | `Palette.faceColours_edgeCount_bounded_difference` |
| 浓度及全部测试的同时成立 | `Palette.faceColour_edgeCount_lower_tail`、`exists_large_faceColour_testDense` |
| `fu-eq:product-obstruction` 的可执行有限模型 | `Palette.GuardedCatalogue.encodedProduct` |
| `fu-lem:face-compiler` 应用于完整 catalogue 乘积 | `UniformPaletteTransfer.graph`、`effectiveGraph` |
| `fu-lem:root-capacity` 与单图 palette 容量 | `UniformPaletteTransfer.deficientCapacity_effectiveGraph_eq_rootClassCapacity`、`deficientCapacity_effectiveGraph_eq_phi` |
| 输出单图的实际 uniform 下界 | `UniformPaletteTransfer.phi_deficientCapacity_le_density_effectiveGraph` |

## 7. 有限检查与正式来源

`verification/Phase12FiniteChecks.lean` 有 9 项可执行检查和 9 个内核证明例。执行结果依次为：

```text
[0, 1, 2]
(1, 0)
(27, 6, false)
(9, 2)
(27, 6)
(0, 1, 0, 1, 0)
(64, 1, 2)
(6, 24)
(1, 1)
```

这些结果分别检查实际删点颜色顺序、非对称 palette 对反向颜色的拒绝、27 个环境元组与 6 个有序边及重复元组排除、限制首坐标后的 9 个元组与 2 个边、无测试时的全域、空 face 类型与零维面的区别、真实测试关系族的计数、孤立点对应的 6 张面与 24 个顺序，以及整个 guarded-product 编码。另用精确计数定理证明 \(k=4,n=2\) 时共有 \(2^{24}=16777216\) 个测试关系族。这里没有运行主定理中巨大参数下的图搜索。

McDiarmid 证明来自正式 Lean 库 StatsMLlib 的固定提交 `edcd3104f1eaf6b2eba9d2fc7ecb0f09aa7f606f`，在工程内保留完整证明并适配到当前工具链。[2] Hoeffding 指数估计接到固定 mathlib 版本中的 `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`。[3] 原作者、Apache 2.0 许可证、原文件散列及适配说明记录在 `SingletonTransfer/Probability/UPSTREAM-StatsMLlib.json` 和同目录的许可证文件中。

最终工程共 193 个模块、25,838 行 Lean 源码；本阶段新增 18 个模块。统一验证重新编译了 18 个新增模块与入口，复用了 174 个源码及编译文件哈希均匹配的历史数学模块。415 个主要声明的公理检查、418 项陈述查询、9 项执行检查及 9 个内核证明例全部通过，零警告。415 个主要声明连同完整传递依赖又通过空环境中的 Lean 内核重放，耗时约 62 秒。公理依赖仅为标准 `propext`、`Classical.choice`、`Quot.sound`；源扫描没有发现证明占位、自设公理、`native_decide` 或 unsafe 声明。逐项结果见 `verification/final-summary.json`、`build-results.json` 和 `kernel-replay.json`。

### 参考来源

[1] H. Lin, G. Sun, G. Wang, W. Zhou, *Uniform Turán densities of k-uniform hypergraphs*, arXiv:2605.15105v1，Theorem 1.4 与 §2。原稿参考文献键为 `LSWZ`。正式文本：[arXiv HTML](https://arxiv.org/html/2605.15105v1)，[版本页面](https://arxiv.org/abs/2605.15105v1)。

[2] StatsMLlib, `Probability/Concentration/McDiarmid.lean`，固定提交：[上游 Lean 源码](https://github.com/Lean-MoDS/StatsMLlib/blob/edcd3104f1eaf6b2eba9d2fc7ecb0f09aa7f606f/StatsMLlib/Probability/Concentration/McDiarmid.lean)。工程中的适配版本是 `SingletonTransfer/Probability/McDiarmid.lean`，完整来源记录见 `UPSTREAM-StatsMLlib.json`。

[3] mathlib4, `Probability/Moments/SubGaussian.lean`，工程固定提交 `065356127b1dc0016f66b7283ce0ce2c4055aa55`：[上游 Lean 源码](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Probability/Moments/SubGaussian.lean)。
