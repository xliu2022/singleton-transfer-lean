# 第十六阶段：实际复杂形计数、条件嵌入与输出参数

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

## 本阶段完成的三段证明

本阶段把上一轮的顶层正则性工具接到了实际复杂形计数。给定满足逐面相对正则性条件的有限复杂形，已经证明真实计数与密度乘积之间的误差界、相对上下界，以及在明确误差预算下的实际宿主嵌入。另一方面，顶层分划存在定理中的测试数已经可以由最终实际分划的大小向量决定。

这些结果均有完整 Lean 证明。复杂形计数所需的切片测试表示、最大面删除顺序、计数求和及实际单射嵌入都已展开证明。

## 1. 实际复杂形及其计数

设 \(I\) 是有限指标集，\(V_i\) 是有限顶点类，记
\[
N=\prod_{i\in I}|V_i|.
\]
每个非空指标集 \(X\) 上有一个实际关系 \(R_X\)，即从每个 \(V_i\)、\(i\in X\) 中各选一个顶点所得赋值的集合。有限模式 \(H\) 由非空指标集组成，并且包含每个成员的所有非空子集。

\(X\) 的 lower domain \(\Omega_X\) 是满足全部真非空子面关系的赋值集合。完整模式的计数 \(M(H)\) 则是满足所有 \(X\in H\) 的关系的全局赋值数。所有顶点类都参与全局赋值，包括没有出现在任何约束中的指标。

当每个 \(R_X\) 在 \(\Omega_X\) 上具有密度参数 \(d_X\in[0,1]\)，并对 `FaceTest 1` 满足误差为 \(\delta_X\ge0\) 的相对正则性，或直接满足同预算的 discrepancy 界时，已经证明
\[
\left|M(H)-N\prod_{X\in H}d_X\right|
\le
\sum_{X\in H}\delta_X|\Omega_X|
       \prod_{i\in I\setminus X}|V_i|
\le N\sum_{X\in H}\delta_X.
\]

第一项保留了每个实际 lower domain 的大小。第二项更便于给统一误差预算。两种估计都允许不同大小的 clusters；计数版本也允许空 clusters。

主要入口位于 `ComplexCounting.lean`：

- `card_globalDomain_approx_product_of_discrepancy`：保留局部 lower-domain 大小的计数界；
- `card_globalDomain_approx_product`：由相对正则性推出同一估计；
- `card_globalDomain_approx_product_full`：全顶点乘积形式；
- `globalDomain_nonempty_of_error_lt_product`：总误差小于密度乘积时，得到一个实际满足全部关系的赋值。

以上声明位于 `SingletonTransfer.Regularity.PartiteComplex` 命名空间。还提供精确 discrepancy 版本，使没有误差的层可以按零误差处理。

## 2. 为什么可以把局部正则性用于全局计数

### 固定外部顶点得到实际测试

将全局赋值分为 \(X\) 内部的选择和 \(I\setminus X\) 外部的选择，已经构造了明确双射。因此任意实际集合的大小，等于它在所有外部选择下的 fiber 大小之和。

如果另一个约束 \(Y\) 不包含 \(X\)，可以选择 \(v\in X\setminus Y\)。固定外部顶点后，\(Y\) 的条件只依赖 \(X\setminus\{v\}\) 上的选择。用实际集合在这个面的限制像构造测试，就得到一张 codimension-one face 上的条件。有限多个这样的条件相交，仍是一个真实的 face-intersection test。

这一表示是已经证明的结论：

`LocalVertices.fiber_globalDomain_isFaceTest`。

因此每个 fiber 的误差可以直接由已有的正则性控制；没有把测试可表示性另列为最终计数定理的假设。

### 每次删除一张最大的面

在当前约束族中选一张基数最大的面 \(X\)。其他面都不包含它，所以以上 fiber 表示适用；与此同时，删去 \(X\) 后，其所有真非空子面仍在。于是 fiber 也确实位于 \(\Omega_X\) 中。

对外部赋值求和得到
\[
\left|M(H)-d_XM(H\setminus\{X\})\right|
\le\delta_X|\Omega_X|
          \prod_{i\in I\setminus X}|V_i|.
\]
删除最大面后，剩余模式仍然向下封闭，可以继续归纳。由于 \(0\le d_X\le1\)，密度因子不会放大此前累积的误差。这就给出前述乘积计数公式。

`CountingDeletions.lean` 证明沿合法删除顺序的通用误差累积；`ComplexCountingStep.lean` 和 `ComplexCounting.lean` 证明实际复杂形满足这些条件。

## 3. 完整下层复杂形的分层公式

在以上逐面正则性或 discrepancy 条件下，若 \(|I|=m\)，模式恰由全部大小介于 \(1\) 与 \(s\) 之间的面组成，单点层保留完整顶点类，而每个 \(j\)-面有共同的密度与误差参数 \(d_j,\delta_j\)，则令
\[
\rho=\prod_{j=2}^{s}d_j^{\binom mj},
\qquad
E=\sum_{j=2}^{s}\binom mj\,\delta_j.
\]
已经精确证明各层的面数为 \(\binom mj\)，并得到
\[
|M-\rho N|\le EN.
\]
若 \(E\le\varepsilon\rho\)，就得到用于 balanced counts 的上下界：
\[
(1-\varepsilon)\rho N\le M\le(1+\varepsilon)\rho N.
\]

单点层采用密度 \(1\) 和精确零 discrepancy，因此公式从 \(j=2\) 开始。这里不需要给恒等的单点层支付一个人为的正误差。高层可以分别使用任意正测试数 \(q_X\)：重复同一个见证就能将一个测试表示成 \(q_X\) 个测试之并。

最自然的总入口是：

- `card_completeDomain_approx_product_of_clique_regularity`；
- `card_completeDomain_relative_bounds_of_clique_regularity`。

它们位于 `CompleteComplexCounts.lean`，假设直接使用实际 lower-subgraph 的 clique-union regularity：关系族全局 coherent，单点关系完整，每个高层测试数 \(q_X>0\)，并且 \(d_j\in[0,1]\)、\(\delta_j\ge0\)。

### 与通常复杂形语言的对应

当关系族 coherent，即每个面关系中的赋值都满足其真子面条件时，对 \(|X|\ge2\) 已证明 \(\Omega_X\) 恰好是其 codimension-one 关系的 clique domain。顶层大小至少为 \(3\) 时，还与支持在所选 clusters 上的实际无序 lower graph 的完整 clique 集合一致。

`ComplexRegularity.lean` 证明 face tests、实际 clique-union tests 和已有 `KGraph.CliqueRegular` 之间的相应双向等价，测试数、密度和误差保持不变。局部赋值与实际 crossing cliques 一一对应，计数没有排列重数。

## 4. 从正计数得到实际宿主嵌入

当各个源 cluster 非空，并且
\[
\sum_{X\in H}\delta_X<\prod_{X\in H}d_X,
\]
计数下界为正，故存在一个真实全局赋值。如果源超图的所有边都属于约束族 \(H\)，且每条边对应的关系都映入宿主边集，则赋值给出实际的单射保边映射。

这一步已证明两种形式：

1. 源指标本身就是宿主 cluster 指标，顶点 \(i\) 映到 \((i,a_i)\)；
2. 预先给定任意单射指标映射 \(\varphi:I\hookrightarrow J\)，顶点 \(i\) 映到 \((\varphi(i),a_i)\)。

所有源顶点都有像，孤立点也包含在内。源图没有边时仍保留所有顶点；若孤立点对应的 cluster 为空，则不能满足所需的正计数条件。

主要入口为 `ComplexEmbedding.lean` 中的
`exists_embedding_of_regular_complex` 和
`exists_indexed_embedding_of_regular_complex`，另有允许精确零误差层的 discrepancy 版本。最终声明不把计数正性或嵌入存在性作为输入前提。

## 5. 测试数由最终实际分划决定

上一阶段先固定测试数 \(q\)。现在允许给定任意函数
\[
r:\bigl(\operatorname{Face}_{k-1}([m])\to\mathbb N\bigr)\to\mathbb N.
\]
输出分划 \(P\) 使用的测试数恰为 \(r(P.\mathrm{size})\)，即在它的整个实际面类大小向量上求值。函数 \(r\) 不必单调。

证明对每个大小界 \(s\) 取有限最大值
\[
R(s)=\max\{r(a):a_X\le s\text{ 对所有 }X\}.
\]
在此前的能量迭代中，失败时使用当前实际请求 \(r(P.\mathrm{size})\)，用 \(R(s)\) 控制类数增长。相应递推为
\[
b_0=1,\qquad b_{n+1}=b_n\,2^{b_n^kR(b_n)}.
\]
误差 \(\delta>0\) 仍然固定，每次失败仍使总能量增长至少 \(\delta^4\)。因此选择 \(L>\binom mk/\delta^4\) 即可先确定统一上界 \(b_L\)，再量化所有非空有限 clusters 和宿主。

总入口：

`FacePartition.exists_scheduled_host_face_regularity_bound_clique_counts`。

对 \(k\ge3\)，它对每个 constituent 控制真实坏 clique 数，正则性的测试数就是 \(r(P.\mathrm{size})\)。常数函数的大小递推已证明精确恢复上一阶段的界。

## 6. 当前与完整 uniform 上界之间的接口

本阶段的计数定理给出了实际 lower complex 的 balanced bounds。将低层误差选得足够小，使其总预算小于所需密度乘积，就可以使用这些结果。

完整 uniform 上界还需要构造满足这些条件的兼容多层分划，并把具体计数应用于清理和 reduced extraction。其中低层误差需要按照最终分划参数选择，当前已完成的输出依赖增强只涉及测试数；误差仍固定。

包含宿主顶层的当前嵌入定理使用显式的“总误差小于所有相关密度乘积”条件。原上界证明所需的更强参数安排，要让顶层误差先于低层密度选定。这个层级更强的 embedding lift 仍待证明。因此完整 uniform 密度等式在本阶段后仍未闭合。

## 模块与验证入口

| 内容 | 新模块（均位于 `SingletonTransfer/Regularity/`） |
|---|---|
| 全局赋值、切片及测试表示 | `AssignmentFibers`、`FiberFaceTests` |
| 实际复杂形、下层 clique 及测试对应 | `ComplexDomains`、`ComplexCliqueDomains`、`ComplexRegularity` |
| 误差累积与实际计数 | `CountingTelescope`、`CountingDeletions`、`ComplexCountingStep`、`ComplexCounting`、`ComplexCountingTests` |
| 完整各层及 balanced counts | `CompleteComplexFaces`、`CompleteComplexCounts` |
| 实际全顶点嵌入 | `PartiteEmbedding`、`ComplexEmbedding` |
| 输出大小决定的测试数 | `ScheduledFaceBound`、`ScheduledFaceRegularity`、`ScheduledHostRegularity` |

本阶段新增 17 个数学模块、2,420 行 Lean 源码、146 个公开声明。六份 `Phase16*Checks.lean` 包含 32 个内核例，覆盖切片计数、合法删除顺序、分层重数、非平凡条件密度、零 discrepancy、孤立点、空 clusters、单射 cluster 映射及非单调测试数函数。

特别地，一个完整计数例使用两个各有两个顶点的 clusters，单点层各允许一个顶点，点对层条件密度为 \(1\)。各层实际测试的 discrepancy 都已证明为零，随后调用总定理得到
\[
M=4(1/2)^2\cdot1=1.
\]

统一验证涵盖 263 个模块、35,634 行项目源码、1,066 项主要声明公理审计和 1,074 项陈述查询，零警告。此次从源码编译了 17 个新增模块及更新后的总入口；其余 245 个数学模块在逐一核对源码、编译产物、工具链和依赖后复用。全部主要声明及其传递依赖通过空环境下的 Lean 内核重放，用时 69.183 秒。六份检查文件的 32 个内核例也全部通过。

源码扫描与公理审计均未发现 `sorry`、自设公理、`native_decide` 或 unsafe 证明声明。项目沿用固定的 Lean 与 mathlib 版本。

详细记录见 `verification/phase16-audit-summary.json`、`verification/final-summary.json`、`verification/phase16-finite-checks.json` 及 `verification/kernel-replay.json`。
