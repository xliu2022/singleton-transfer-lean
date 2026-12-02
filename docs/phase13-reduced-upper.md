# 第十三阶段：reduced hypergraph 的容量上界

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

## 本阶段完成了什么

本阶段完成 uniform palette 上界证明中的有限 reduced hypergraph 部分，包括允许任意非空有限类大小的压缩定理，以及压缩后的 Ramsey–palette 容量上界。原始超图的 uniform 密度到 reduced graph 的正则性与嵌入桥仍待形式化。

设 \(\mathcal F\) 是有限 \(k\)-图族，\(k\ge3\)，令

\[
\alpha=\operatorname{deficientCapacity}(A_{\mathcal F}),
\]

其中 \(A_{\mathcal F}\) 包含每个禁图的所有顶点顺序对应的面 palette。已经证明：对每个 \(\varepsilon>0\)，存在 \(N_0\)，使得所有至少有 \(N_0\) 个指标的 \(\mathcal F\)-free reduced graph 都满足

\[
R\text{ is }d\text{-dense}\quad\Longrightarrow\quad d\le\alpha+\varepsilon.
\]

这里对原始顶点类的大小没有统一上界要求。等价的强制嵌入结论也已证明：充分大的 \((\alpha+\varepsilon)\)-dense reduced graph 必须包含某个 \(F\in\mathcal F\) 的 reduced embedding。

主要入口为：

```lean
SingletonTransfer.ReducedGraph.eventually_density_le_capacity
SingletonTransfer.ReducedGraph.eventually_embeds_above_capacity
```

另有 `eventually_density_le_capacity_of_size_bound`：禁族不必有限，只需各成员的顶点数有统一有限上界。

## 压缩定理及其量词

本阶段的核心是实际证明以下量词顺序：

\[
\forall\varepsilon>0\quad
\exists s=s(k,\varepsilon)>0\quad
\forall m\ge k\quad
\exists N_0\quad
\forall N\ge N_0.
\]

对任意 \(d\)-dense、\(N\) 个指标的 reduced graph，可以选出 \(m\) 个指标，并从每个面类抽取恰好 \(s\) 个带标签的样本，使所得各 constituent 的密度至少为 \(d-\varepsilon\)。样本允许重复，重复位置按不同标签计数。

Lean 入口：

```lean
ReducedGraph.exists_contraction
ReducedGraph.exists_contraction_subset
```

第二个版本允许在任意线序类型的有限指标集内压缩，同时保留所有原来的类标签。

`s` 在 `m` 之前选定。这让后续能够先确定 palette 的颜色数，再调用 Ramsey 定理选择所需的指标数。若样本大小依赖最终指标数，就不能直接完成这一步。

## 证明如何连接

### 1. 实际的 reduced graph 与嵌入

每个 \((k-1)\)-指标集 \(X\) 对应一个非空有限类 `Fin (size X)`。每个 \(k\)-指标集的 constituent 是其 \(k\) 个面类的依赖乘积上的一个有限关系，坐标顺序沿用删除递增顶点的 `faceTuple`。

`ReducedGraph.Embedding` 保存原图全体顶点的单射和一致的面类选择。孤立顶点也占用不同指标。不同源面的像落在不同的带类标签的集合中，因此标准 reduced map 对面映射的单射要求得到保留。面选择扩展到未使用的类时取任意合法标签；类非空保证扩展存在。

`Embedding.projectSamples` 证明采样后的嵌入可以投回原系统，原图顶点的单射保持不变。`Embedding.projectRestriction` 证明限制指标集也保持这一性质。因此采样和限制都保持 `FreeFamily`。

### 2. 同时避开小坏集

已证明 LSWZ Lemma 2.8 对应的有限选择结论。若每个面类中的每个 extension 坏集至多占 \(1/(3k)\)，足够大的指标集包含一个指定大小的子集，使其所有面都能同时选择一个元素，避开所有保留 extension 的坏集。

证明包括有限 Ramsey 的位置着色、固定 anchors、双计数，以及在避开少于 \(m\) 个点时插入指定顺序的有限构造。形式化中采用 \(k\) 个大小 \(2m+1\) 的有序块；\(m\ge k\ge3\) 给出 \(k(2m+1)<3km\)，保留了 \(1/(3k)\) 的坏集常数。

主要入口：

```lean
BadSets.exists_avoiding_finset
BadSets.exists_avoiding_subset
```

### 3. 一轮同时抽样

对有限类上的 \([0,1]\)-值函数，实际证明了均匀独立抽取 \(t\) 个位置时的下尾界

\[
\Pr\!\left(\overline f_{\rm sample}\le\overline f-\delta\right)
\le e^{-2\delta^2t}.
\]

这里概率就是坏样本数除以全部样本数，期望就是有限平均。证明复用第十二阶段已经核验的 bounded differences 定理，并证明一个样本坐标改变时平均值至多改变 \(1/t\)。

对有限 profile 族取并事件界后，将坏集视为样本列表的坏集，再调用同时避开坏集的定理。由此得到一个全局样本选择，在保留下来的全部面和 extension 上同时满足所需的平均值下界。

`Reduced.Sampling.exists_simultaneous_samples_subset` 的样本长度也在目标子集大小之前选定。

### 4. 混合 profile 与多轮迭代

选择正整数 \(r\)，使

\[
\frac{\binom{k}{2}}r\le\frac\varepsilon2,
\qquad \delta=\frac{\varepsilon}{2k}.
\]

profile 中的零表示原始类的均匀分布，正整数表示已经选出的某轮样本的经验分布；正标签不重复。在第 \(j\) 轮后保持

\[
\text{mixed density}\ge
d-\delta\,\#\{\text{非零坐标}\}.
\]

新 profile 中至多有一个坐标使用新轮次。将该坐标恢复为零后，前一轮的下界适用；一轮同时采样再付出一次 \(\delta\) 损失。

`RoundStep.lean` 证明这一步的实际选择，`RoundIteration.lean` 在嵌套指标集上完成归纳。每次归纳只增大中间指标数，不改变已经选定的 \(r,t\)。

形式化对抽样约束使用全部 `Fin k → Fin r` profile。用 \((r^k)^{k-1}\) 作为其数量的一个上界，选择足够大的 \(t\) 满足

\[
(r^k)^{k-1}e^{-2\delta^2t}\le\frac1{3k}.
\]

这个上界较宽，但仍只依赖 \(k,\varepsilon\)，足以证明压缩定理的全部量词。它没有改变原稿单图转移的 \(Q(k,h)\) 阈值。

### 5. 合并各轮

将 \(r\) 轮、每轮 \(t\) 个位置拼接为 \(s=rt\) 个标签。已证明其真实计数密度等于先对 round map、再对轮内位置取平均。

注入的 round map 对应恰好 \(k\) 个非零坐标，密度至少为 \(d-\varepsilon/2\)。round map 发生碰撞的比例至多为 \(\binom{k}{2}/r\)。两部分合并，得到 \(d-\varepsilon\) 的下界。证明允许 \(d-\varepsilon/2\) 为负，没有使用将负下界乘以好事件比例的不正确推理。

### 6. Ramsey 提取与容量

统一类大小 \(s\) 后，每个 constituent 都是 `Fin s` 上的一个 palette。可能的关系恰有 \(2^{s^k}\) 种。有限 Ramsey 定理给出一个统一 palette \(P\)，满足

\[
d-\varepsilon\le\frac{|P|}{s^k}\le\lambda(P).
\]

若原 reduced graph 避开 \(\mathcal F\)，则 \(P\) 对全部禁图、全部顶点顺序均 deficient：否则 face coloring 可以沿保序顶点嵌入扩展成一个 reduced embedding，投回原系统产生矛盾。因此

\[
\lambda(P)\le\operatorname{deficientCapacity}(A_{\mathcal F}).
\]

这闭合了任意类大小的 reduced 容量上界。

## 源文件地图

| 内容 | 文件 |
|---|---|
| reduced graph、面类与嵌入 | `Reduced/Basic.lean`、`Reduced/Extensions.lean` |
| face coloring 与所有顶点顺序 | `Reduced/Palette.lean` |
| 采样和限制保持禁形 | `Reduced/Projection.lean`、`Reduced/Restriction.lean` |
| 同时避开坏集 | `Reduced/BadSetsInterpolation.lean`、`Reduced/BadSets.lean` |
| 有限抽样、阈值、乘积平均 | `Reduced/SamplingBasic.lean`、`Reduced/SamplingBounds.lean`、`Reduced/SamplingProducts.lean` |
| 一轮同时抽样 | `Reduced/SimultaneousSampling.lean` |
| mixed density 与条件测试 | `Reduced/MixedRounds.lean`、`Reduced/ExtensionTests.lean` |
| profile 与多轮归纳 | `Reduced/RoundProfiles.lean`、`Reduced/RoundStep.lean`、`Reduced/RoundIteration.lean` |
| 拼接与压缩 | `Reduced/RoundConclusion.lean`、`Reduced/Contraction.lean` |
| Ramsey 与最终上界 | `Reduced/Homogeneous.lean`、`Reduced/FixedCapacity.lean`、`Reduced/Capacity.lean` |

以上路径均相对于 `SingletonTransfer/`。

## 尚未完成的接口

已经证明的是 reduced graph 上的上界。要得到实际的

\[
\pi_{\rm unif}(\mathcal F)
\le\operatorname{deficientCapacity}(A_{\mathcal F}),
\]

还需证明：由足够大的原始均匀稠密超图得到合适的 reduced graph，并将其中的 reduced embedding 提升为原超图中的实际嵌入。这是 LSWZ Theorem 2.4 使用的超图正则性及嵌入步骤。本工程没有将它声明为公理，也没有把实际 uniform 密度改定义为 palette 容量。

第十二阶段的反向不等式、单图构造以及精确容量变换继续保留。下一步应围绕上述正则性与嵌入接口展开；完成后才可合成实际 uniform 密度的完整等式。

可直接承接本轮结果的待证目标如下。固定有限禁图族、`k ≥ 3` 和 `0 ≤ d ≤ 1`；给定 `γ > 0` 与 reduced 指标数下界 `m₀`，先选择 `η > 0` 和宿主阈值 `N`，再对每个 `n ≥ N` 及实际超图 `G` 证明：

```text
G.TestDense (TestSystem.completeLayer k) d η
且 G 避开禁图族
    ⇒ 存在 m ≥ m₀ 及 reduced graph R，
       R.UniformDense (d - γ)，且 R 避开同一禁图族。
```

自由性应由真实的嵌入提升定理得到：`Embedding F R` 推出 `KGraph.Embedding F G`。现有采样投影只在 reduced systems 之间投影，不能替代此步骤。接回实际密度上确界时，应沿用已有的“每个禁图都有边”条件；reduced 上界本身不需要这一条件。

与原文的无序 clique 测试对齐时，还应证明 ordered edge count 等于 `k!` 乘以对应无序边数，而完整测试域至少含有 `k!` 乘以 clique 数的 ordered tuples。在 `d ≥ 0` 时，误差准确变为 `η*n^k/k!`；重复 tuple 只增大测试域，这一步不需要另加碰撞损失。

## 来源与验证记录

数学证明参照 [LSWZ, §2, Lemmas 2.5–2.8](https://arxiv.org/html/2605.15105v1)，并针对有限禁族接入本工程已有的 all-order face-palette 容量。有限 Ramsey 定理、概率浓缩和 weighted mean 接口均来自工程内已经核验的证明；本阶段所有新引理均附完整 Lean 证明。

最终编译、公理审计、有限实例和空环境内核复核分别记录于 `verification/build-results.json`、`verification/axioms.log`、`verification/phase13-finite-checks.json` 和 `verification/kernel-replay.json`。当前工程的汇总为 `verification/final-summary.json`。


### 本次核验结果

- 新增 21 个数学模块，工程共 214 个模块、28,658 行 Lean 数学源码。
- 本轮从源码编译全部 21 个新模块和更新的入口模块，共 22 个；其余 192 个既有数学模块经源码与 `.olean` 哈希核验后复用。
- 559 个主要声明通过公理审计，567 个声明查询通过；所有允许依赖仅为 `propext`、`Classical.choice` 和 `Quot.sound`。
- 8 组有限执行检查及 22 个 kernel examples 通过，包括不同面类大小、删除坐标顺序、重复样本的真实重数、round 拼接、profile 范围、碰撞数量与孤立顶点。
- 主要声明及全部传递依赖在空环境 Lean 内核中重新验证通过。
- 全工程零编译警告；源码检查没有 `sorry`、`admit`、自定义 `axiom`、`native_decide` 或 `unsafe`。
- Lean 与 mathlib 版本保持不变。
