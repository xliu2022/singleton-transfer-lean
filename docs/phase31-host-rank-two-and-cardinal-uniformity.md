# 第三十一阶段：实际二阶宿主近似与指标数量统一阈值

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li、Xizhi Liu

## 1. 本轮闭合的实际构造

本轮从任意旧一元标签及任意二元宿主颜色出发，实际构造有界数量的等大单色子顶点类，以及同一份二阶层次 `Q` 和颜色解码器。该层次具有指定正则性、精确商余等分、近等分密度、完整轮廓的相对体积控制和全部完整轮廓非空，并精确捕获初始一元标签。最终总入口不再接收一个预先给定的正则源或均衡下层。

主要入口位于 `SingletonTransfer.Regularity.ComplexPartition`：

```lean
exists_rankTwo_host_source_construction
exists_host_rankTwo_approximation_bound
exists_host_rankTwo_decoding_before_errors
```

最后一个定理先选择二阶颜色数 `M`，再接受任意最终误差及测试数函数。它直接读取同一个原始宿主集合着色 `H`，比较对象是实际保留顶点中属于不同子类的点对。父类型相同而子类不同的点对也包括在比较中，其代价由明确的碰撞项支付。

这是实际 rank≤2 层次的宿主近似。一般多秩加强正则性、原始高秩宿主在最终 polyads 上的 irregular mass、完整 host-to-reduced 组装及 uniform 密度恒等式仍未闭合。

## 2. 最强入口的量词及保证

固定旧类数 `m>0`、旧颜色数 `c>0`、初始一元字母表、丢弃比例 `0<ρ<1`、编辑预算 `ν>0`，以及新字母表的下界 `M₀` 和整除要求 `D₀>0`。定理先给出

\[
M\ge M_0,\qquad D_0\mid M,\qquad M>0.
\]

然后才接受任意函数

\[
\eta(t)>0,\qquad 0<\sigma(t)<1,\qquad q(t)\in\mathbb N_{>0}.
\]

这些函数都不要求单调。随后选择子类数量界 `U`；给定后选的子类大小整除常数 `D>0` 后，才选择旧类阶数阈值 `N`。所有实际顶点类、初始一元层次和宿主着色都在 `N` 之后输入。

对等大旧类 `|V_i|=n≥N`，输出实际单色分块 `P`，公共子类大小 `h>0`，子类数 `t≤U`，以及同一个 `Q,decode`。主要性质为：

| 对象或性质 | 形式化保证 |
|---|---|
| 实际顶点 | 子类是原父类中的真实子集，全部坐标嵌入联合单射 |
| 父类覆盖 | 父映射满射，每个旧类保留子类 |
| 整除 | `D ∣ h` |
| 体积 | 保留数 `R=th` 与实际 exceptional 数之和精确等于 `mn` |
| 丢弃 | 实际 exceptional 总数至多 `ρmn`，且 `R>0` |
| 初始捕获 | `Q.truncate` 精确细化初始 unary hierarchy 的实际 parent pullback |
| 二阶颜色胞 | 同一 `Q` 的每个 pair colour cell 在其实际下边界上正则，目标密度为 `1/M` |
| 精确等分 | 各胞大小由 `equitableTarget` 的商余公式给出 |
| 近等分 | `ApproxEquitableCells Q η(t)` |
| 完整轮廓 | `BalancedProfiles Q σ(t)`，全部完整 profiles 非空 |
| 实际宿主误差 | 对保留的 child-crossing pairs，`2E/R² ≤ ν+n/R` |

由于一元字母表大小为一，完整轮廓数为 `M^(choose(t,2))`。轮廓体积满足

\[
(1-\sigma(t))\frac{h^t}{M^{\binom t2}}
\le |\operatorname{fiber}(Q,p)|
\le (1+\sigma(t))\frac{h^t}{M^{\binom t2}}.
\]

其中非空性依赖实际 `h>0` 和公开的 `σ(t)<1`，没有把任意正的均衡误差误认为足以保证非空。

## 3. 修正阈值对实际指标类型的依赖

此前局部分割及 selected hierarchy completion 的阶数阈值可以依赖预给的实际 child index type。本轮直接统一面测试数量：对 `|I|≤t`，用

\[
q\binom{t}{k-1}
\]

控制 concentration argument 中的测试指数。相应 `N` 在实际 `I` 之前选择。无需先建立完整的索引重标号理论。

`CardinalUniformColourApproximation` 的源误差量词为

\[
c,M,\gamma>0
\longrightarrow \exists\delta>0
\longrightarrow k,q,t,\rho>0
\longrightarrow \exists N>0
\longrightarrow I,V,e,\Omega,f.
\]

其输出仍是实际等分标签和 decoder，改色数至多 `2c/M·|Ω|`。源误差不依赖后来给出的秩、测试数、指标数量界或边界体积下界。

相同的统一方法已经逐秩传递到完整 selected hierarchy completion。`CardinalUniformSelectedHierarchyCompletion` 与 `CardinalUniformParentCompletion` 的 `δ,N` 都先于实际 child index type，只依赖它的数值数量上界。后者仍明确要求旧 crossing 层次足够强的正则性与真实边界体积比例；本轮没有把这些条件认作任意高秩顶点细分的自动性质。

## 4. 实际宿主源的构造顺序

二阶情形的关键是粗层标签为 unary 标签，可以通过真实单色顶点块吸收。令 `s=A.size` 为实际粗分割大小向量，先在每个可能的 `s` 上安排

\[
H(s)=\max(1,\sup s),\qquad K(s),\qquad T_c(s).
\]

`H(s)` 是吸收一元标签所需的字母表界；`K(s)` 控制公共块大小；`T_c(s)` 控制子类数。对所有 `t≤T_c(s)`，取源误差的有限正下界 `εmin(s)` 与测试数的有限上界。

实际块大小满足 `n≤2K(s)h`，故任何包含该 child pair 的旧 unary 关系胞都具有比例下界

\[
\alpha_s=(2K(s))^{-2}.
\]

相应宿主源误差选择为

\[
\gamma(s)=\min\{\alpha_s,\;\varepsilon_{\min}(s)\alpha_s/2\}.
\]

旧 regular source 限制到实际 child pair 后，重新以该 pair 的实际密度为中心，正则误差为

\[
\max\{\gamma(s)/\alpha_s,\;2\gamma(s)\}
\le\varepsilon_{\min}(s).
\]

这些安排先于 phase28 宿主正则化给出的统一界 `T`。取得 `T` 后，仅在 `s≤T` 的有限向量盒上取最大值，以统一最终阶数阈值和子类数量界。证明没有用事后的 `γ(T)` 替代点值安排 `γ(s)`。

父类型相同的子类对使用明确常色，因而同一个 `parentColourPullback` 在所有 child pairs 上都有正则性。该默认色在最终实际宿主误差比较中由碰撞质量另行支付。

## 5. 同一个二阶层次与计数预算

`UnaryBoundaryRelations` 证明：一元字母表大小为一时，rank-one hierarchy 在任意面上的实际 relation 都是整个赋值空间。因此可以实际构造唯一一元标签，再分别构造二阶标签，并用 `Labeling.extend` 组装成同一个 `Q`。

`RankTwoColourApproximation` 同时证明该 `Q` 的 regularity、exact equitability、approximate equitability、每个 pair 的全部颜色非空及 decoder 编辑界。新增秩计数的均衡误差为

\[
\binom t2\,\gamma\,M^{\binom t2}.
\]

`ScheduledRankTwoApproximation` 取

\[
\gamma(t)=\min\left\{
\eta(t),\;
\frac{\sigma(t)}{\binom t2 M^{\binom t2}+1}
\right\},
\]

从而支付完整 profile balance。对应源误差函数 `ε(t)` 先于测试函数选择，数值阶数请求 `order(t)` 先于具体有限指标类型。

`MonochromaticUnaryCapture` 把初始标签接回最终层次：实际块对 `C` 单色且 `C.Refines P₀`，所以这些块上的任何一元 hierarchy 都精确细化 `P₀` 的 parent pullback。此步骤没有假设旧一元字母表本来就是一。

## 6. 实际宿主、联合注入与最终解码误差

`ParentAssignmentCounts` 先证明实际集合恒等式

\[
\operatorname{toEdge}(\operatorname{parentEmbedding}(x))
=\operatorname{image}(\operatorname{vertexMap})(\operatorname{toEdge}(x)).
\]

联合顶点单射随后给出跨不同子面的计数注入。即使多个子面来自同一个父面，旧错误仍只计一次：

\[
E(f^\uparrow,g^\uparrow)\le E(f,g).
\]

`ParentHostSourceEdits` 定义 `hostFaceSource H`，使旧面源及保留子面源都实际读取同一个 `H`。crossing compatibility 由上述集合恒等式证明，不再是调用方提供的条件。

若旧面逐面的编辑预算为 `ν₀n²`，新 pair 的逐面 decoder 预算为 `βh²`，则

\[
E\le \binom m2\nu_0 n^2+B_{\mathrm{collision}}+\binom t2\beta h^2.
\]

旧项没有乘以子面数量。以真实保留顶点数 `R=th` 归一化得到

\[
\frac{2E}{R^2}
\le \nu_0\left(\frac{mn}{R}\right)^2+\frac nR+\beta.
\]

最强入口先选可整除的 `M` 使 `β=2c/M≤ν/2`，并把旧宿主预算定为

\[
\nu_0=\frac{\nu(1-\rho)^2}{2}.
\]

实际 retained/discarded 恒等式给出 `mn/R≤(1−ρ)⁻¹`，故

\[
\boxed{\frac{2E}{R^2}\le\nu+\frac nR.}
\]

`M` 的选择发生在任意最终 `η,σ,q` 之前。右侧 `n/R` 为明确保留的父类型碰撞项，不能省略或包含在已经承诺的 `ν` 中。

`DiscardedVertexMass` 另证明 actual joint vertex image 的补集恰有 `Σ exceptional` 个顶点。对于任意实际 `k`-图，被这些丢弃点碰到的边，以原宿主顶点数 `Nold` 归一化，满足 `k!·lostEdges/Nold^k≤kρ`。这是独立的丢点预算，分母与保留域改色预算不同。

## 7. 模块对应

| 模块组 | 作用 |
|---|---|
| `CardinalUniformFaceSplit`, `CardinalUniformColourApproximation`, `CardinalUniformFiberSplit` | 分割阈值先于实际指标类型；实际颜色近似与 fibres 等分 |
| `CardinalUniformSelectedRankCompletion`, `CardinalUniformSelectedHierarchyCompletion`, `CardinalUniformParentCompletion` | 任意有界指标类型上的逐秩及完整 selected/collision completion |
| `ParentColourSource`, `UnaryParentSourceRegularity`, `PairParentSourceRegularity`, `PairParentBlockSource` | 同一个实际父源；真实 unary 单色块的包含、体积与正则性 |
| `UnaryBoundaryRelations`, `TotalColourApproximation`, `RankTwoColourApproximation`, `ScheduledRankTwoApproximation` | 构造同一二阶层次、profile balance 及实际 decoder |
| `MonochromaticUnaryCapture`, `RankTwoHostSourceConstruction`, `HostRankTwoApproximation` | 从任意原始 pair source 产生实际子类和相容二阶层次 |
| `ParentAssignmentCounts`, `ParentSourceEditCounts`, `ParentHostSourceEdits`, `ParentDecodedSourceEdits` | 联合注入、原源编辑、真实宿主与最终 decoder 的总计数 |
| `DiscardedVertexMass`, `RetainedPairEditBudget`, `HostRankTwoDecodedApproximation` | 真正丢弃集合、保留体积预算和先选 `M` 的实际宿主总入口 |

所有声明的完整名称、假设和范围在 `docs/theorem-map.json` 中逐模块列出。

## 8. 尚未完成的主线

本轮消除了二阶层次构造中的 supplied regular source 和 supplied balanced prefix，也统一了 selected hierarchy completion 的指标类型依赖。以下内容仍是实际缺口：

1. 对 rank≥3 的任意实际宿主源，联合构造兼容此前各层的源正则性、真实边界体积和共同 decoder。高秩粗标签不是 unary 颜色，不能直接沿用单色顶点分块的吸收论证。
2. 实例化 phase30 的有损停止构造。该状态系统固定 `I,V`；本轮真实顶点细分改变为 `J,W`，尚未提供跨顶点域的统一 potential 或固定顶点域上的完整共同 decoder 步骤。
3. 在实际多秩构造内闭合依赖整个最终字母表向量的参数范围，不能以预先给定的允许范围代替它的存在性，也不能仅靠增大字母表满足任意快速下降的容差函数。
4. 将原宿主的 top irregular mass、最终 reduced extraction、strong counting 和 repeated-type embedding 联合到同一实际数据，完成 uniform 密度恒等式。

最后的宿主误差定理计数 child-crossing pairs；同一个子类内部的点对不在这个计数域中。最终全图结论仍须对它们以及丢弃顶点作相应处理。对同一个 child `Q` 的两种源，本轮有实际能量差界；这没有宣称跨不同顶点域的能量单调性。

## 9. 验证方式

固定 Lean 4.35.0-rc2 和固定 mathlib 提交。所有新模块使用 `-j1` 与默认 heartbeats，局部实例均使用唯一名称。统一构建、完整 statement 查询、允许公理审计、源与产物哈希核对，以及全部主要声明传递依赖的空环境内核重放构成最终验证。未另增仅复述实现的有限例检查。

最终数值与构建报告哈希见本文件末尾的本轮核验记录，以及 `verification/phase31-audit-summary.json`。

## 10. 本次最终核验记录

本阶段新增 **24 个数学模块、3,005 行 Lean 源码、69 个定理和 10 个定义**，共 79 项公开主声明。统一验证覆盖 **467 个模块、65,233 行源码、2,377 项主要声明公理审计和 2,385 项陈述查询**，编译零警告。成功统一构建从源码编译全部新模块与总入口（25 个模块），复用 442 个源码及产物哈希匹配的基线数学模块；基线数学源码全部保持不变。全部主要声明与完整传递依赖通过独立空环境内核重放（75.558 秒）。允许公理仅为 Classical.choice、Quot.sound、propext；证明空缺、自定义公理、native_decide 和不安全声明均为零。所有新模块使用默认 heartbeats 和 -j1；本轮未另增有限例检查。完整验证及独立语义审查见 verification/phase31-audit-summary.json 与 verification/phase31-semantic-review.json。
