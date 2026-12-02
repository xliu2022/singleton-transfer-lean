# 第二十阶段：兼容多层分划的实际构造

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

## 已完成的存在性结论

本阶段把单层等分拆分组装成完整的、参数预先给定的多层正则等分体系。主入口是

`SingletonTransfer.Regularity.ComplexPartition.exists_regular_equitable_hierarchy_bound`。

固定有限有序指标集 \(I\)，记 \(m=|I|\)。预先给定层数 \(s\)、各层标签数 \(a_j\)、测试数量 \(q\)，以及正则误差 \(\delta_j\)，满足

\[
a_1=1,\qquad a_j\ge1\ (2\le j\le s),\qquad
q\ge1,\qquad \delta_j>0\ (2\le j\le s).
\]

存在 \(N\ge1\)，使对所有 \(n\ge N\) 和所有大小恰为 \(n\) 的有限顶点类 \((V_i)_{i\in I}\)，存在一个实际标签体系 \(P\)，同时满足：

1. **边界兼容。** 每个高层 cell 都是在其实际低层边界内按自身标签切出的集合；其各低层限制与已构造的标签一致。
2. **精确等分。** 在每个 \(j\)-层边界 \(\Omega\) 内，前 \(|\Omega|\bmod a_j\) 个 cell 的大小为 \(\lfloor|\Omega|/a_j\rfloor+1\)，其余大小为 \(\lfloor|\Omega|/a_j\rfloor\)。所有点都被保留。
3. **指定目标密度。** 每个 \(2\le j\le s\) 层的 cell 相对其实际边界，以 \(1/a_j\) 为目标密度，对 \(q\) 个子复杂形团测试的并满足误差 \(\delta_j\) 的正则性。
4. **全部完整 profiles 被实现。** 每种独立的面标签选择，都由实际的全局顶点选择实现。因而每个兼容边界上确实有规定数量的互不相同、非空的 cells。

最后一点还有定量形式。完整 profile 总数为

\[
L_s=\prod_{j=2}^{s}a_j^{\binom mj}.
\]

每个完整 profile 的实际纤维大小介于

\[
\frac{n^m}{2L_s}
\quad\text{和}\quad
\frac{3n^m}{2L_s}
\]

之间。下界 \(N\) 先于顶点类及其具体元素选择。用户指定的正误差无需满足额外的小误差预算；构造会在内部选用更小的正误差，最终再放宽到所要求的误差。

## 如何把单层结果组装起来

### 保留已有层，再添加一层

`Labeling.extend` 从秩至多为 \(r\) 的实际标签体系和一族 \((r+1)\)-面上的新标签函数，构造秩至多为 \(r+1\) 的体系。新增层只使用新标签，所有旧标签函数保持原样。

`Labeling.truncate_extend` 给出精确等式

```lean
(P.extend L).truncate (Nat.le_succ r) = P
```

关系与边界的集合等式也逐一证明。新秩面上的旧关系恰好就是新 cell 的边界，新 cell 则恰好是该边界被新标签筛出的纤维。因此旧层的正则性与等分性质可直接保留，新层的局部结论可拼成整个体系的结论。

### 所有边界上的局部标签拼成一个函数

一个面的不同低层 profiles 给出互不相交的实际边界。`glueFiberLabels` 在每个边界使用分别选出的标签函数，得到整个面指派空间上的一个总标签函数。

关键集合等式为：旧边界中被总函数标记为某颜色的点集，恰好等于该边界原先构造的局部颜色块。空边界也包含在等式中。

各边界分别使用同一个统一规模下界。这个下界不依赖旧标签类型或边界数量，拼接也不另行增加误差。

### 边界的大小来自已有计数

`BoundaryVolumes` 将全局 profile 的体积下界传到实际局部边界。固定面 \(X\) 外的顶点选择后，全局 profile 的相应切片包含在其 \(X\) 上的局部关系中。因此

\[
|\text{全局纤维}|
\le |\text{局部关系}|\cdot|\text{外部顶点选择}|.
\]

消去正的外部因子，就能把全局相对体积下界传到局部关系。一个实际实现的局部 profile 可以补齐外部顶点，成为某个实际全局 profile 的限制；于是同一下界适用于每个非空的局部边界。

本步骤调用原有的全局 `RegularCells` 和 profile 计数定理，没有另加局部正则性假设。

### 统一安排每个前缀的误差

对固定的最终标签数，`HierarchyBudgets` 选择较小的正误差 \(\varepsilon_j\le\delta_j\)，使每个前缀 \(t\le s\) 都满足

\[
\sum_{j=2}^{t}\binom mj\varepsilon_j\le\frac{1}{2L_t},
\qquad L_t=\prod_{j=2}^{t}a_j^{\binom mj}.
\]

这给出了下一层所有非空边界所需的正体积比例。每次增加一层，把此前的规模下界和新一层的规模下界取最大值；有限次迭代得到一个先于全部顶点类选择的统一下界。

最终体积估计仍使用构造时较小的 \(\varepsilon_j\)。随后通过正则性对误差的单调性，得到用户要求的 \(\delta_j\)。

## 精确保留给定的低层分划

另一个端点是

`SingletonTransfer.Regularity.ComplexPartition.exists_balanced_hierarchy_extension_bound`。

预先指定 \(1\le r\le s\)、标签数和正误差，并假设这些误差满足所有上述前缀计数预算。存在一个统一规模下界，使每个满足原有正则性和等分条件的实际低秩体系 \(P\)，都能扩展为高秩体系 \(Q\)，且

```lean
Q.truncate hrs = P
```

这里的等式保留每个原有标签函数。输出仍有逐层正则性、精确等分、全部 profile 的实际实现和半倍至一点五倍的体积界。下界先于顶点类和给定的 \(P\) 选择。

给定的低层体系只能使用其已有正则性，因此这个扩展定理保留明确的前缀预算。它没有把输入的误差自动改成更小的误差。

## 主要模块

| 内容 | 模块 |
|---|---|
| 按秩截断和逐层添加，实际集合等式 | `RankTruncation`、`RankExtension` |
| 正则性和精确等分的组装 | `RankRegularity`、`RankEquitability` |
| 全局计数传到局部边界 | `BoundaryVolumes` |
| 局部标签拼接和统一边界拆分 | `FiberLabeling`、`FiberRegularSplit` |
| 统一的一层扩展 | `RankExtensionExistence` |
| 兼顾全部前缀的小误差选择 | `HierarchyBudgets` |
| 固定参数的完整体系存在性 | `HierarchyExistence` |
| 保留给定低层体系的迭代扩展 | `HierarchyExtension` |

检查文件为 `verification/Phase20*Checks.lean`。覆盖空秩和一元层、旧标签精确保留、实际边界及新 cell 的集合等式、整除边界的等大小、不同边界上的不同局部规则、未使用标签、全局到局部体积消去、多层存在性、全部高层 cell 的非空性，以及从给定二层体系向四层体系的统一扩展。

## 验证结果

本阶段新增 11 个数学模块、1,376 行 Lean 源码和 77 个公开声明。统一验证记录涵盖 321 个模块、43,170 行源码；其中本轮编译 11 个新模块及更新的总入口，复用的 309 个数学模块均核对了源码和已验证编译产物的哈希。

1,528 项主要声明通过公理审计，1,536 项陈述查询通过检查，五份检查文件中的 35 个内核例全部通过，编译零警告。全部主要声明及其传递依赖通过从空环境开始的 Lean 内核重放。源码扫描没有证明空缺、自定义公理、`native_decide` 或不安全证明声明。统一证据见 `verification/final-summary.json`、`verification/phase20-finite-checks.json` 和 `verification/kernel-replay.json`。

## 与主定理后续步骤的关系

目前已经构造出固定参数的完整兼容多层体系，也能在前缀预算下精确保留给定的低层体系。加强正则性引理还要求同一分划同时正则化给定宿主的顶层边集、细化规定的完整初始分划，并按要求的最终输出参数满足误差函数。这些条件需要与已有粗细正则化、密度保持和实际改色结果进一步结合。

随后还需完成宿主到最终 reduced 对象的整合，以及顶层误差先于低层密度选取的强嵌入。完整 uniform 密度等式仍待这些步骤闭合。
