# 第二十三阶段：实际初始分划、顶点类限制与改动后的正则性

论文：**From forbidden families to single forbidden hypergraphs**  
作者：**Heng Li, Xizhi Liu**

本阶段给出了原稿核心扩张证明实际调用的初始顶点分划：避开固定 core，保持所有邻域 membership 标签，把剩余顶点切成等大的实际块，并在宿主出现之前安排块数、整除性和丢弃比例。随后在这些块上显式放置全一标签的完整初始体系。另一个完成的连接是实际顶点类限制与标签改动的计数和正则性传递；其中顶层改动预算按旧实际边界归一化，保留了顶层误差先于低层密度选择的顺序。

这些结果提供加强宿主正则性构造所需的初始数据和稳定性接口。宿主适配的多层正则近等分构造，以及它到最终 reduced 对象的整合，仍是主线中待完成的两步。

## 1. 固定 core 和颜色后的实际等大块

设宿主顶点集为有限集 \(X\)，\(N=|X|\)，固定 core 为 \(S\subseteq X\)，其大小至多为 \(L\)。一个标签函数 \(f:X\to C\) 记录希望保留的原始信息，且 \(|C|\le b\)。在论文应用中，\(f(x)\) 可以取为顶点 \(x\) 在全部指定 core 邻域中的 membership 向量，所以同色块中的所有顶点具有相同的这些邻域归属。

给定正整数 \(K,D\)，取

\[
h=D\left\lfloor\frac{N}{KD}\right\rfloor.
\]

`nonempty_initialVertexPartition` 将已有 `exists_label_chunks` 应用于补集 \(X\setminus S\) 的实际子类型。每个旧颜色分别切出大小恰为 \(h\) 的完整块，随后把块重编号为 `Fin P.count`。core 与所有不足一块的余项形成实际 exceptional 集 \(R\)。结构 `InitialVertexPartition S f h` 保存以下数据和证明：

- 每个块是原宿主中的 `Finset X`，大小恰为 \(h>0\)，并具有一个固定的旧颜色；
- 不同块互不相交，各块与 \(R\) 不交，所有块与 \(R\) 恰好覆盖 \(X\)；
- \(S\subseteq R\)，且
  \[
  |R|\le |S|+|C|(h-1).
  \]

记块数为 \(t\)。`count_mul_size_add_exceptional` 给出精确恒等式

\[
th+|R|=N.
\]

`P.VertexClass i` 是第 \(i\) 块的实际顶点子类型。`vertexEmbedding` 给出

\[
\left(\coprod_{i\in\operatorname{Fin}(t)}P.\mathrm{VertexClass}(i)\right)
\hookrightarrow X,
\]

其像恰好是所有保留顶点，且每个坐标点的原颜色等于该块记录的颜色。这一接口可以直接用于后续实际坐标限制和超图关系的读取。

## 2. 先选块数，再接受整除常数

最终入口是

```lean
exists_initialVertexPartition_parameters_before_divisibility
```

其量词顺序为

\[
(t_0,L,b,\rho>0)
\Longrightarrow K
\Longrightarrow D>0
\Longrightarrow N_0
\Longrightarrow X,C,S,f.
\]

先选 \(K>0\)，满足

\[
t_0+b+1\le K,\qquad b+1\le\rho K.
\]

后续正则性输入可以根据 \(2K\) 给出自己的整除常数 \(D\)。在它给定之后，再取明确阈值

\[
N_0=2KD+2KL>0.
\]

因此允许 \(D\) 依赖已经固定的 \(K\)，不存在块数与整除常数的循环依赖。原接口 `exists_initialVertexPartition_parameters` 仍保留，适用于 \(D\) 已经给定的调用。

对所有 \(N\ge N_0\)、\(|C|\le b\)、\(|S|\le L\) 和实际颜色函数，输出的块满足

\[
Kh\le N\le2Kh,\qquad L\le h,
\qquad t_0\le t\le2K,
\qquad D\mid h,\quad D\mid th,
\qquad |R|\le\rho N.
\]

前两个乘法不等式正是 \(N/(2K)\le h\le N/K\) 的无分数形式。块数上界来自 \(th\le N\le2Kh\)。块数下界使用

\[
N=th+|R|\le(t+b+1)h,
\]

再与 \(Kh\le N\) 比较。丢弃比例由

\[
|R|\le L+b(h-1)\le(b+1)h\le\rho Kh\le\rho N
\]

直接得到。所有界都针对实际删除的顶点集，且在固定 core 的具体位置、具体邻域标签和宿主顶点类型出现之前已选好参数。

## 3. 实际块上的完整初始体系

`ComplexPartition.completeLabeling V s` 在每个非空、秩至多为 \(s\) 的面上使用唯一标签，即各层字母表大小均为一。它是显式定义，构造不需要随机拆分或存在性选择。

对任意完整 profile，已经证明：实际 relation、实际 lower domain 和全局 profile fiber 均为各自赋值空间的 `Finset.univ`。完整 profile 的总数恰为一。由此得到精确的 `EquitableCells`；对任意各层正误差和任意测试数，也得到 `RegularCells`。一般版本允许空顶点类：正则性只在非空实际边界上要求，正误差又保证被测试的集合非空。

应用到第二节得到的块，`P.completeHierarchy s` 就是原稿采用的完整 crossing 初始 family。每个实际类的大小为 \(h>0\)，每个局部 relation 和唯一完整 profile 都非空，而且

\[
|\operatorname{fiber}(P.\mathrm{completeHierarchy}(s),p)|=h^t.
\]

主要接口是 `completeHierarchy_equitableCells`、`completeHierarchy_regularCells`、`completeHierarchy_card_fiber` 以及对应的非空性声明。初始邻域信息由顶点块保留，高层唯一标签提供原稿所需的完整 crossing relations。

## 4. 限制实际顶点类时，关系和测试如何变化

给定每个坐标上的实际嵌入 \(\iota_i:W_i\hookrightarrow V_i\)，`LocalVertices.mapEmbedding` 将新局部赋值映入旧赋值空间。`vertexPullbackRelations` 把实际关系限制到这些子类上。它满足精确恒等式

\[
\iota(R_W(X))=R_V(X)\cap\prod_{i\in X}\iota_i(W_i),
\]

\[
\iota(\Omega_W(X))=\Omega_V(X)\cap\prod_{i\in X}\iota_i(W_i).
\]

限制与每个真子面条件、全局满足赋值及 coherent 性均相容。这里没有用名义体积替代实际边界大小。

当面大小 \(k\ge2\) 时，所有 \((k-1)\)-面看得到每个坐标，所以新空间中的每个 \(q\)-面测试映成旧空间中的同一个 \(q\)-面测试。`FaceTest.image_mapEmbedding` 保持测试数不变。秩一的零维测试看不到顶点所属子类，不能直接使用这一同测试数结论；检查文件给出了相应的具体反例。

若旧关系在旧实际边界上以目标密度 \(d\)、误差 \(\delta\) 正则，且

\[
|\Omega_W(X)|\ge\alpha|\Omega_V(X)|,
\qquad0<\alpha\le1,
\]

则限制后仍以目标密度 \(d\)、同一测试数 \(q\) 正则，误差为 \(\delta/\alpha\)。这个实际边界体积条件是调用时需要支付的切片预算。以新实际密度为中心的版本，在新边界为允许测试且 \(\delta\le\alpha\) 时给出误差

\[
\max\{\delta/\alpha,2\delta\}.
\]

`Labeling.vertexPullback` 将整个多层标签体系限制到子类。旧标签、完整 profiles、细化关系及各层实际边界均精确拉回。`RegularCells.vertexPullback` 在逐秩实际边界体积预算下给出整个限制后体系的正则性。

这些接口使用同一指标集上的坐标子类。若后续构造还改变类型指标，可与第二十二阶段的类型映射接口组合；局部关系和测试所需的单射条件仍按具体面检查。

## 5. 一次面标签改动影响多少实际赋值

对同一顶点类和同一字母表上的两个体系 \(P,Q\)，令

\[
A_Y=\{x:P.\mathrm{label}_Y(x)\ne Q.\mathrm{label}_Y(x)\}.
\]

如果 \(Y\subseteq X\)，这些改变在 \(X\) 上产生的 cylinder 恰有

\[
|A_Y|\prod_{i\in X\setminus Y}|V_i|
\]

个赋值。`splitLocalEquiv` 和 `card_localCylinder` 通过实际赋值双射证明这个公式，包括空面和某个外部类为空的情形。

由此，完整 profile 改变的实际赋值集合等于所有选中面改动的 global cylinders 之并。若

\[
|A_Y|\le\eta_Y\prod_{i\in Y}|V_i|,
\]

则任意给定 profile \(p\) 的 fiber 改动满足

\[
|\operatorname{fiber}(P,p)\mathbin\triangle\operatorname{fiber}(Q,p)|
\le\left(\sum_Y\eta_Y\right)\prod_i|V_i|.
\]

将所有 profile 的对称差大小相加，每个改变 profile 的赋值恰好贡献两次：离开旧 profile 一次，进入新 profile 一次。

同样，面 \(X\) 上 relation 的改动只可能由 \(Y\subseteq X\) 的标签改动造成；其 lower domain 的改动只可能由非空真子面造成。令

\[
B_X=\sum_{\substack{Y\text{ 被选中}\\Y\subseteq X,\ |Y|<|X|}}\eta_Y,
\qquad N_X=\prod_{i\in X}|V_i|.
\]

`lowerDomain_relation_edit_bound` 给出

\[
|\Omega_P(X)\mathbin\triangle\Omega_Q(X)|\le B_XN_X.
\]

特别地，仅改变 \(X\) 自身的标签不会改变 \(X\) 的低层边界。`lowerDomain_volume_after_label_edits` 则把旧体积界 \(|\Omega_P(X)|\ge\rho N_X\) 转成

\[
|\Omega_Q(X)|\ge(\rho-B_X)N_X.
\]

## 6. 小的实际标签改动保持低层正则性

环境改变后，新测试 \(B\) 被分成 \(B\cap\Omega_P\) 和新增点。`FaceTest.inter_one` 证明，与一个实际低层边界相交仍然是同样数量的面测试。因此测试表示不需要作为一个额外的未证明前提传入多层端点。

假设旧 cell 在其真实边界上以密度 \(d\in[0,1]\)、误差 \(\delta\) 正则；旧边界体积至少为 \(\rho N_X\)；真子面改动总量为 \(B_X<\rho\)，自身标签改动比例至多为 \(\eta_X\)。若

\[
\delta+B_X+\eta_X\le(\rho-B_X)\varepsilon^2,
\qquad\varepsilon>0,
\]

则新 cell 在其新实际边界上以同一密度、同一测试数、误差 \(\varepsilon\) 正则，而且新边界非空。这个结论由 `regularOn_relation_of_small_label_edits` 给出。

整个层次的入口 `regularCells_of_small_label_edits` 从旧体系的 `RegularCells` 和已有 profile 计数预算出发，自动提供所有旧边界的正体积界，再用上式处理每个面。输入包括实际标签改动的大小；输出是新体系的 `RegularCells`。

## 7. 先给统一改动容差，再给宿主和两个体系

`exists_uniform_hierarchy_edit_tolerance` 将上一节的逐面预算封成一个统一存在结论。固定指标集、层数 \(s\)、字母表 \(a\)、测试数函数 \(q\)、旧误差 \(\delta_j\) 和新误差 \(\varepsilon_j>0\)。

这里沿用 \(a_1=1\)，要求各相关层 \(a_j>0\)、\(\delta_j\ge0\)，并要求秩在 \(2,\ldots,s\) 内的面满足 \(q(X)>0\)。令

\[
A=|\operatorname{Profile}(I,s,a)|,
\qquad \rho=\frac{1-\sigma}{A}>0,
\qquad M=|\operatorname{completeFaces}(s)|.
\]

要求已有计数预算

\[
\sum_{j=2}^s\binom{|I|}{j}\delta_j\le\frac\sigma A,
\qquad\sigma<1,
\]

以及各层严格余量

\[
\delta_j<\rho\varepsilon_j^2.
\]

定理先给出一个 \(\theta>0\)，随后才接受实际有限非空顶点类以及同一字母表上的 \(P,Q\)。若 \(P\) 具有旧正则性，且每个实际面上的标签改动至多占 \(\theta\) 比例，则 \(Q\) 具有新正则性，并且对所有 \(p\)

\[
|\operatorname{fiber}(Q,p)|
\ge\frac{\rho}{2}\prod_i|V_i|>0.
\]

证明统一选择 \(\theta\)，使

\[
M\theta\le\rho/2,
\qquad
\delta_j+(M+1)\theta
\le(\rho-M\theta)\varepsilon_j^2.
\]

有限多个秩允许取共同正容差；空秩区间和没有选中面的体系也包含在声明中。这是一个宿主之前选参的稳定性定理。它以已经正则的 \(P\) 及一个确实只作少量修改的 \(Q\) 为输入；构造满足这个改动预算的宿主适配 \(Q\) 仍需后续证明。

## 8. 顶层按旧边界归一化，保留参数顺序

顶层正则性不能用完整赋值空间粗略替代旧边界来归一化，否则旧顶层误差会额外除以很小的低层 profile 体积。`TopRegularityEdits` 直接以旧实际边界 \(|\Omega|\) 衡量改动。

通用定理 `RegularOn.edit_ambient_of_relative_budget` 使用旧边界 \(\Omega\) 非空、\(E\) 在 \(\Omega\) 上已有目标密度 \(d\in[0,1]\) 和误差 \(\delta\ge0\) 的正则性，以及所要求的新误差 \(\varepsilon>0\)。允许的测试与旧边界相交后仍须属于同一测试族；实际面测试的这一性质已由前面的交测试定理提供。取 \(0\le\beta<1\)，并假设

\[
|\Omega\mathbin\triangle\Omega'|\le\beta|\Omega|,
\qquad |(E\mathbin\triangle F)\cap\Omega'|\le\eta|\Omega|,
\qquad\beta<1.
\]

若

\[
\delta+\beta+\eta\le(1-\beta)\varepsilon^2,
\]

则新边界非空，\(F\) 在 \(\Omega'\) 上具有同一目标密度的 \(\varepsilon\)-正则性。旧误差 \(\delta\) 保持原来的尺度。

顶层宿主边集保持固定时取 \(F=E\)、\(\eta=0\)。`exists_top_edit_tolerances` 对任意 \(0<\varepsilon\le1\) 先给出

\[
\delta=\beta=\varepsilon^2/4>0,
\qquad\delta+\beta\le(1-\beta)\varepsilon^2.
\]

这个选择先于低层密度、字母表和实际宿主。低层数据给定后，若旧边界至少为 \(\rho N_X\)，再要求实际真子面改动总量满足

\[
B_X\le\beta\rho.
\]

于是 \(|\Omega_P\mathbin\triangle\Omega_Q|\le\beta|\Omega_P|\)，可以调用上述相对预算。`regularOn_top_of_label_edits` 给出同一目标密度、同一 \(q\) 的顶层正则性；它允许顶层面大小超过标签体系当前的最大秩。若 \(q>0\) 且 \(\varepsilon\le1\)，`regularOn_top_of_label_edits_at_density` 进一步证明新实际密度与原目标密度相差至多 \(\varepsilon\)，并给出以新实际密度为中心的 \(2\varepsilon\)-正则性。

因此可先按第二十二阶段的强计数要求固定顶层容差，再在低层数据出现后缩小实际标签改动预算。低层 profile 体积只影响后选的改动容差，不回头改变先选的顶层正则误差。

## 9. 模块对应与后续连接

| 内容 | 模块 |
|---|---|
| core 外同色实际块、Sigma 注入、精确覆盖与丢弃界 | `InitialVertexPartition` |
| 块数、整除性、先 K 后 D 再宿主的统一参数 | `InitialVertexPartitionBounds` |
| 实际块上的完整初始体系及精确体积 | `InitialCompleteHierarchy` |
| 坐标嵌入、实际关系与边界的精确限制 | `VertexClassRestriction` |
| 同测试数的子类测试传递和切片正则性 | `VertexClassTests`, `VertexClassRegularity` |
| 完整标签体系、细化关系和正则性的顶点类限制 | `VertexClassLabeling` |
| 实际 cylinder 的精确扩展数与全局关系改动界 | `AssignmentCylinderCounts` |
| 标签改动引起的 profile、cell 和边界改动 | `ComplexLabelEdits` |
| 环境与关系同时改变时的有限计数预算 | `RegularityAmbientEdits`, `FaceTestAmbientEdits` |
| 从实际标签改动得到新边界体积与低层正则性 | `ComplexEditRegularity` |
| 宿主出现前选择统一正改动容差 | `UniformHierarchyEdits` |
| 顶层相对边界预算与先于低层数据的容差 | `TopRegularityEdits` |

当前还需要构造一个同时满足宿主顶层正则性、低层倒数目标密度与近等分要求，并在最终细参数处满足误差函数的实际体系。第二十一阶段吸收宿主正则化标签所得的新层，其颜色可能具有任意实际密度；本阶段没有证明这类任意新层可以只作小修改就得到正则等分层。上述稳定性接口将用于证明具体构造完成后，原来已经获得的性质仍被保留。

工程中的 `EquitableCells` 要求边界内精确的商余大小。这是已经证明的一种较强构造性质；任意顶点子类限制和标签改动一般不保留它。原稿后续计数使用的是倒数目标密度处的正则性、由此得到的近等分体积以及实际 cells 的非空性。完整加强构造可以按这些实际需要安排输出，不应把精确商余等分当成每次操作都必须保持的不变量。

完成这一宿主体系后，还需将实际顶层密度、异常质量和已有的共同标签清理接入最终 reduced 对象，并使用第二十二阶段的强计数与重复类型嵌入完成 lift。完整 uniform 密度等式仍待这条主链闭合。

公开声明与论文位置见 [theorem-map.json](theorem-map.json)。本阶段实际检查包含固定 core 的等大块与完整初始 hierarchy、后选依赖 K 的阶乘整除常数、空边界、坐标限制的同测试数条件，以及实际改动预算。统一编译、声明查询、公理审计和空内核重放的最终记录由 `verification/final-summary.json` 及对应阶段报告提供。

## 10. 最终验证记录

本阶段新增 **14 个数学模块、2,217 行 Lean 源码、137 个公开声明**。当前工程共 **367 个模块、49,898 行源码**。本轮从源码编译全部 14 个新模块及更新的总入口；其余 352 个数学模块在核对源码与编译产物哈希后复用。全部模块零警告，Lean 版本与依赖锁定保持不变。

**1,887 项主要声明**通过公理审计，**1,895 项陈述查询**全部通过；全部主要声明及其传递依赖通过从空环境开始的独立 Lean 内核重放。三份检查文件中的 **12 个内核例**全部通过，没有使用 `#eval` 替代证明。全部导出源码和本阶段检查源码中的证明空缺、自定义公理、`native_decide` 及不安全证明声明均为零。

论文映射现有 **159 组条目**。新增的 11 组覆盖本阶段全部 137 个公开声明；原 148 组的既有身份、声明和来源引用保持不变。证据分别见 `verification/phase23-audit-summary.json`、`verification/phase23-finite-checks.json`、`verification/kernel-replay.json` 和 `verification/final-summary.json`。
