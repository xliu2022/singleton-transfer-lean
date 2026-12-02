# 第十阶段：普通 Turán 密度与单图转移

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

本阶段把前一阶段构造出的实际普通超图障碍接到普通 Turán 密度。核心接口已经证明：对每个成员有边、顶点数有统一有限上界的禁用族 \(\mathcal F\)，

\[
\pi(\mathcal F)
=\sup\{\lambda(G):G\text{ 是有限简单 }k\text{-图，且没有任何 }F\in\mathcal F\text{ 到 }G\text{ 的同态}\}.
\]

这对应原稿 `fu-eq:ordinary-interface`。有限禁用族是它的特例。结合实际有限乘积障碍，定理 1.1 的 ordinary 分支现已完成：构造出的同一个有限简单超图满足

\[
\pi(H_{\rm ord})=\Phi_{q,k}\bigl(\pi(\mathcal F)\bigr).
\]

标准整数极值序列也已证明收敛到这个值。

## 1. 两个归一化如何对应

对 \(n\) 个顶点的简单 \(k\)-图 \(G\)，代码分别定义

\[
d(G)=\frac{|E(G)|}{\binom nk},
\qquad
u(G)=\Lambda_G(1/n)=\frac{k!|E(G)|}{n^k}.
\]

`KGraph.edgeDensity` 使用普通极值问题的二项式分母，`KGraph.uniformValue` 使用 palette 的均匀概率权重。对 \(n>0\)、\(n\ge k\)，已经证明

\[
u(G)=d(G)\frac{(n)_k}{n^k},
\qquad
d(G)-\frac{\binom k2}{n}\le u(G)\le d(G).
\]

因此固定的密度余量足以吸收两种归一化之间的差。底层对象始终是无序边的实际有限简单超图；`KGraph.Embedding` 要求全顶点单射且保边，`KGraph.Hom` 允许不在同一条边上的顶点合并。

## 2. 下界：有权同态禁图给出任意大的禁图宿主

设 \(G\) 不接收任何 \(F\in\mathcal F\) 的同态，\(\mu\) 是 \(G\) 上的概率权重。独立抽样 \(x:[n]\to V(G)\)，在 \([n]\) 上实际定义克隆图 `G.clone x`：一个 \(k\)-集合为边，当且仅当它的像是 \(G\) 的边。投影 \(x\) 是图同态，所以每个这样的克隆仍然不含 \(\mathcal F\) 的嵌入。

第九阶段的精确经验权重恒等式现在给出

\[
\mathbb E\,u(G\mathbin{\mathrm{clone}}x)
=\frac{(n)_k}{n^k}\Lambda_G(\mu).
\]

结合上一节的精确归一化等式，可消去共同因子 \((n)_k/n^k>0\)。于是对任意 \(a<\Lambda_G(\mu)\) 和每个 \(n\ge k\)、\(n>0\)，都有一个实际 \(n\)-顶点克隆，其普通边密度大于 \(a\)。先对权重、再对所有同态禁图取上确界，得到

\[
\sup_{G\in\mathscr D_{\rm ord}}\lambda(G)\le\pi(\mathcal F).
\]

有限乘积抽样恒等式和图投影给出了这个下界所需的实际宿主。

## 3. 上界：密度余量产生完整 blowup

### 一个小图有正密度的标号副本

固定 \(a<d\)，取足够大的固定样本规模 \(m\)。若大宿主 \(H\) 满足 \(d(H)\ge d\)，均匀独立抽样得到的克隆平均值仍比 \(a\) 高出固定余量。因为克隆值至多为一，高值样本占有正比例；再扣除至多 \(\binom m2/n\) 的重复顶点概率，仍有正比例的样本既高值又单射。

所有样本图都定义在同一个 `Fin m` 上，因此只有有限多种。按实际样本图分组，至少一个 \(m\)-顶点图 \(J\) 满足 \(u(J)>a\)，并在 \(H\) 中拥有至少 \(\delta n^m\) 个标号嵌入，其中 \(\delta>0\) 与 \(n\) 无关。`KGraph.exists_dense_many_embeddings` 给出这一步的实际有限计数结论。

### 正密度关系中有全局注入的完整 box

对于关系 \(R\subseteq[n]^d\)，先在实际有限乘积概率空间中证明

\[
\left(\mathbb E F\right)^{L^d}
\le
\mathbb E\prod_{a:[d]\to[L]}F\bigl(i\mapsto x_i(a_i)\bigr)
\qquad(F\ge0).
\]

证明对坐标数归纳，每一步使用有限 Jensen 与交换求和。取 \(F=1_R\)，若 \(|R|\ge\delta n^d\)，完整 box 的概率至少为 \(\delta^{L^d}\)。全部 \(dL\) 个位置发生任意碰撞的概率至多为 \(\binom{dL}{2}/n\)。只要

\[
\frac{\binom{dL}{2}}n<\delta^{L^d},
\]

就存在全局单射 \(f:[d]\times[L]\hookrightarrow[n]\)，使每个 transversal \(i\mapsto f(i,a_i)\) 都在 \(R\) 中。

`WeightedKernel.exists_dense_box` 给出只依赖 \(d,L,\delta\) 的规模阈值；`exists_dense_box_fintype` 允许任意有限坐标类型和宿主类型。证明包括空坐标与零边长情形。

### 从同态提升为真实嵌入

把 \(R\) 取为 \(J\) 到 \(H\) 的标号嵌入函数集，完整 box 就给出实际 \(J(L)\) 到 \(H\) 的嵌入。另一方面，若有同态 \(F\to J\)，且 \(L\ge|V(F)|\)，给每个源顶点使用不同的复制标签，便得到 \(F\hookrightarrow J(L)\)。标签分配覆盖整个顶点类型，因此孤立点同样保留。

令 \(a\) 等于 ordinary 同态禁类容量。任何满足 \(u(J)>a\) 的有限图都接收某个 \(F\in\mathcal F\) 的同态，否则其 Lagrangian 就会超过该容量。取 \(L\) 至少为禁用族的共同顶点数上界，以上两步于是迫使每个充分大的 \(d\)-稠密宿主包含某个 \(F\)。这证明

\[
\pi(\mathcal F)\le\sup_{G\in\mathscr D_{\rm ord}}\lambda(G).
\]

原稿通过有限的合法同态像族组织这一步；代码直接使用“高值小图必接收某个禁图同态”的接口 `eventually_embeds_of_hom_forcing`，得到同样的普通密度结论。

## 4. 与有限乘积障碍的衔接

第九阶段已经构造实际简单 \(k\)-图 `GuardedCatalogue.ordinaryGraph`。令 \(A_F=F.\mathrm{toPalette}\)，并记

\[
\alpha=\operatorname{ordinaryDeficientCapacity}(A),
\qquad
\beta=\operatorname{ordinaryRootClassCapacity}(A,q).
\]

已有的两个同态性质是：构造图不映入根删除类中的任何图，而每个 Lagrangian 大于 \(\beta\) 的有限普通图都接收它的同态。因此其单图同态禁类容量等于 \(\beta\)。代码还证明构造图确实有边：如果它没有边，任意常值映射都会给出到单顶点空图的同态，而该空图属于根删除类，与障碍性质矛盾。

对输入族和输出单图分别使用普通密度接口，再代入根删除类容量公式，得到

\[
\pi(H_{\rm ord})
=\beta
=\Phi_{q,k}(\alpha)
=\Phi_{q,k}\bigl(\pi(\mathcal F)\bigr).
\]

最终构造是 `OrdinaryTransfer.graph F hF hsize hk hq`，直接接受实际 `KGraph` 禁用族。输入沿用原稿条件：\(k\ge3\)，禁用族有限非空，各成员有边且顶点数至多 \(h\)，\(q\ge Q(k,h)\)。\(h\ge k\) 由这些条件自动推出，调用者不必另外提供。\(Q\) 使用第八阶段已经实现的原稿参数；构造只依赖禁用族与整数参数，不需要知道输入密度的数值。

`OrdinaryTransfer.density_graph_eq` 给出上述密度等式；`ordinary_transfer` 同时给出输出图有边、密度等式，以及不存在到任何根类普通图的实际图同态。它们对应原稿 `paper-thm:polynomial`、`fu-thm:transfer` 的 ordinary 部分，以及 `fu-eq:product-obstruction`。

### 从有限输入直接计算原阈值

`SelectorParameters.computedQ` 是只用自然数运算定义的可执行函数。`computedQ_eq` 证明它对所有自然数 \(k,h\) 都**精确等于原来的 \(Q(k,h)\)**。证明把 \(\eta\) 的倒数写成明确的自然数 `M k`，得到 `eta_eq_one_div_M` 和 \(t=hM\)，继而把原稿最大值中的十项逐一写成自然数。原定义中的实数幂与向上取整因此被精确计算。

最终接口自动取

\[
h_{\mathcal F}=\max\{k,\max_{F\in\mathcal F}|V(F)|\},
\qquad
Q_{\mathcal F}=\mathrm{computedQ}(k,h_{\mathcal F})=Q(k,h_{\mathcal F}).
\]

`OrdinaryTransfer.computedThreshold` 计算这个阈值；`effectiveGraph F hF hk q hq` 直接构造输出图，自动提供顶点数上界。调用者只需给出有限非空图族、各成员有边、\(k\ge3\) 和整数 \(q\ge Q_{\mathcal F}\)。`density_effectiveGraph_eq` 与 `effective_ordinary_transfer` 给出对应的密度等式和结构结论。构造图与阈值都由有限输入确定。

## 5. 普通整数极值序列

`OrdinaryDensity.extremalNumber` 定义实际 \(n\)-顶点禁图宿主可以达到的最大边数，并证明最大值由某个具体宿主达到。对全部 \(m\)-顶点诱导子图双计数，每条边出现恰好 \(\binom{n-k}{m-k}\) 次，得到诱导密度的精确平均公式。因此

\[
\frac{\operatorname{ex}(n,\mathcal F)}{\binom nk}
\le
\frac{\operatorname{ex}(m,\mathcal F)}{\binom mk}
\qquad(k\le m\le n).
\]

结合任意大禁图宿主定义的上确界及其强迫性质，证明标准极限

\[
\lim_{n\to\infty}
\frac{\operatorname{ex}(n,\mathcal F)}{\binom nk}
=\operatorname{OrdinaryDensity.density}(\mathcal F).
\]

对实际输出图，`OrdinaryTransfer.tendsto_extremalNumber_graph` 将这个极限写成

\[
\lim_{n\to\infty}\frac{\operatorname{ex}(n,H_{\rm ord})}{\binom nk}
=\Phi_{q,k}\bigl(\pi(\mathcal F)\bigr).
\]

自动计算阈值的版本为 `OrdinaryTransfer.tendsto_extremalNumber_effectiveGraph`。

## 6. 关键声明与原稿对应

下表中的声明均省略共同前缀 `SingletonTransfer`；源码路径相对于 `SingletonTransfer/`。

| 数学步骤 | Lean 声明 | 文件 |
|---|---|---|
| 普通边密度与均匀加权值 | `KGraph.uniformValue_eq_edgeDensity_mul`、`edgeDensity_sub_choose_div_le_uniformValue` | `Hypergraph/EdgeDensity.lean` |
| 实际克隆及其投影 | `KGraph.clone`、`cloneProjection` | `Hypergraph/Blowup.lean` |
| 同态与足够大 blowup 中的嵌入 | `KGraph.hom_iff_embedding_blowup` | `Hypergraph/Blowup.lean` |
| 精确克隆期望与密度下界 | `KGraph.mean_uniformValue_clone`、`exists_clone_density_gt` | `Hypergraph/CloneDensity.lean` |
| 有限 box 的 Jensen 下界 | `WeightedKernel.pow_mean_le_boxMean` | `Weighted/BoxMean.lean` |
| 正密度关系的全局注入 box | `WeightedKernel.exists_dense_box`、`exists_dense_box_fintype` | `Weighted/DenseBox.lean` |
| 某个稠密小图具有正密度副本 | `KGraph.exists_dense_many_embeddings` | `Theorems/DenseCopies.lean` |
| 完整 grid 给出实际 blowup 嵌入 | `KGraph.blowupEmbeddingOfTransversals` | `Hypergraph/Blowup.lean` |
| 同态强迫阈值变成嵌入强迫阈值 | `OrdinaryDensity.eventually_embeds_of_hom_forcing` | `Density/OrdinaryUpper.lean` |
| `fu-eq:ordinary-interface`，有界阶版本 | `OrdinaryDensity.density_eq_ordinaryDeficientCapacity_of_bounded` | `Density/OrdinaryUpper.lean` |
| `fu-eq:ordinary-interface`，有限族版本 | `OrdinaryDensity.density_eq_ordinaryDeficientCapacity` | `Density/OrdinaryUpper.lean` |
| 实际障碍图有边 | `Palette.GuardedCatalogue.ordinaryGraph_edges_nonempty` | `Theorems/OrdinaryObstructionCapacity.lean` |
| 输出单图的同态禁容量等于根类容量 | `Palette.GuardedCatalogue.ordinaryGraph_ordinaryDeficientCapacity_eq` | `Theorems/OrdinaryObstructionCapacity.lean` |
| 直接接受图族的可计算构造 | `OrdinaryTransfer.graph` | `Theorems/OrdinaryTransfer.lean` |
| ordinary 多项式转移 | `OrdinaryTransfer.density_graph_eq`、`ordinary_transfer` | `Theorems/OrdinaryTransfer.lean` |
| 原阈值的自然数算法及精确等式 | `SelectorParameters.computedQ`、`computedQ_eq` | `Weighted/SelectorParametersComputable.lean` |
| 由有限输入自动取得阈值与输出图 | `OrdinaryTransfer.computedThreshold`、`effectiveGraph` | `Theorems/OrdinaryEffectiveTransfer.lean` |
| 可计算阈值下的完整 ordinary 总入口 | `OrdinaryTransfer.effective_ordinary_transfer` | `Theorems/OrdinaryEffectiveTransfer.lean` |
| 普通整数极值序列的标准极限 | `OrdinaryDensity.tendsto_extremalNumber_div_choose` | `Density/OrdinaryExtremal.lean` |
| 构造图的标准极限形式 | `OrdinaryTransfer.tendsto_extremalNumber_graph` | `Theorems/OrdinaryTransfer.lean` |
| 自动阈值构造图的标准极限 | `OrdinaryTransfer.tendsto_extremalNumber_effectiveGraph` | `Theorems/OrdinaryEffectiveTransfer.lean` |

## 7. 本阶段边界与验证

普通密度接口使用有限独立抽样、有限双计数和实际图构造。完整 box 存在性、同态提升、标准极限均已给出证明。

第十一阶段已完成 general palette 的面着色实现 `fu-lem:face-compiler`，见 [phase11-face-compiler.md](phase11-face-compiler.md)。uniform 与 vertex–pair 完整转移、cherry 分支，以及定理 1.2 对多个 test systems 与余度的同步有理转移仍待后续证明。\(\Phi\) 的后续严格单调、逆公式与代数结论，以及应用中引用的外部基准密度定理，也不属于本阶段的完成范围。

模块编译、声明审计和空内核重放的统一结果以 `verification/final-summary.json`、`verification/build-results.json` 和 `verification/kernel-replay.json` 为准。本说明不另列容易过期的模块或审计目标数量。
