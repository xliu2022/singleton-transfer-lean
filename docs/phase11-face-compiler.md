# 第十一阶段：从 palette 障碍到面着色超图

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

本阶段证明原稿 `fu-lem:face-compiler`。输入为有限禁用族 \(\mathcal F\)、有限 \(k\)-ary palette \(P\) 和整数 \(q\ge0\)。每个禁图有边，且 \(P\) 不能映入对应根删除类 \(\mathscr C_q\) 的任何成员。代码构造实际有限 \(k\)-图 \(H\)，并证明：

1. \(H\) 有边，且具有 \(P\)-面着色。
2. 对全部 \((k-1)\)-面任意赋予 \([q]\cup\{*\}\) 标签，必有一条边的两个不同面使用同一根标签，或者有某个 \(F\in\mathcal F\) 的副本，其全部边面都标为 \(*\)。
3. 对每个 \(T\in\mathscr C_q\)，\(H\) 在任何顶点顺序下都没有 \(T\)-面着色。

总存在性入口是 `Palette.exists_face_compiler`，可执行构造是 `FinitePalette.faceCompiler`，其完整性质由 `faceCompiler_properties` 给出。假设为 \(k\ge2\)，覆盖原稿的 \(k\ge3\)。这一实现引理本身允许 \(q=0\)，不需要乘积选择命题中的大参数下界。副本使用整个源顶点集上的单射保边映射，因此保留孤立点。

## 1. 面、顺序与根标签

`Face d V` 是 \(V\) 的实际 \(d\)-元子集。若 \(e=\{v_0<\cdots<v_{k-1}\}\) 是一条边，`KGraph.faceTuple` 给出的元组按顺序删去 \(v_0,\ldots,v_{k-1}\)。`G.facePalette` 的颜色集包含全部 \((k-1)\)-面；其允许元组来自实际边。因而面着色正好是 `KGraph.FaceColouring G P`，即这个 face palette 到 \(P\) 的同态。

`Palette.FaceFamily` 枚举每个输入图到有限序数集的全部双射，从而包含全部顶点顺序。它保留孤立点和不属于任何边的面。定理 `deficient_iff_no_colouring_any_order` 证明：相对于这族 palettes 的 deficient 条件，恰好是在任何顺序下都不能给任何输入图着色。

根标签函数写成

\[
\rho:C(P)\longrightarrow\operatorname{Option}([q]),
\]

其中 `none` 表示数据标签 \(*\)，`some r` 表示根 \(r\)。`exists_rootClass_hom_iff_rootLabelling` 证明

\[
P\longrightarrow T\in\mathscr C_q
\quad\Longleftrightarrow\quad
\exists\rho:\ 
\begin{cases}
\text{每个允许元组不重复根标签；}\\
P[\rho^{-1}(*)]\text{ deficient。}
\end{cases}
\]

正向把目标根标签拉回。反向的 `rootLabellingMap` 将根颜色送到对应的根，将每个数据颜色保留为独立颜色，得到到实际根扩张的同态 `rootLabellingHom`。数据颜色集为空时，这个定义仍然成立。

## 2. 所需的有限有序 Ramsey 定理

原稿引用有序关系结构的自由拼接 Ramsey 定理。工程内证明了这里需要的专门结论，其起点为 mathlib 的有限 Hales–Jewett 定理。

设 \(B\) 是有限有序顶点集上的部分 \(d\)-面着色，原颜色集为 \(C\)。给定一个原颜色 \(c\) 和有限非空新标签集 \(\kappa\)，`Ramsey.exists_ordered_face_ramsey` 给出有限扩张 \(D\)：任意新标签函数都存在一个保序的 \(B\) 副本，使原来颜色为 \(c\) 的面得到同一新标签。嵌入精确保留部分着色，包括 `none`。

证明分为以下几步。

- `Ramsey.Partite` 用 Hales–Jewett 线构造局部 partite 幂。变量位置给出各部件的单射；所得副本保持所有原关系值，并统一指定颜色的 transversals。
- `PartiteStructures` 与 `PartiteConstruction` 把局部扩张与整个结构自由拼接。对有限个底层面逐个处理，使新标签只依赖底层面。
- `FiniteSets` 以有限归纳证明普通子集 Ramsey 定理。`FaceSeed` 在每个可能的底层保序副本上放入一份原结构，随后利用子集 Ramsey 选出需要的副本。
- `FaceStructures` 把 partite 关系变成全部面上的部分着色；`FaceRamsey` 将整体顶点集按部件排序并重标号为 `Fin n`。

再对有限原颜色集逐个应用上述定理，`Ramsey.exists_canonical_faces` 得到

\[
\forall\eta\ \exists f\ \exists\rho:C\to\kappa,\qquad
B(s)=c\Longrightarrow\eta(f(s))=\rho(c).
\]

这里 \(f\) 同时精确保留 \(B\) 的完整部分着色。该 Ramsey 接口包含空原颜色集、\(d=0\) 和空原顶点集；新标签集仍要求非空，在实现引理中它是始终非空的 \(\operatorname{Option}([q])\)。

## 3. 模板怎样产生真实超图

`Palette.FaceTemplate.exists_template` 构造一个有限部分着色模板，包含三类互不相交的块：每个原颜色的一张面，每个允许元组的一组 \(k\) 个顶点，以及每个输入图在每个顺序下、每种实际 \(P\)-面着色的一份完整副本。跨块的面留为空色。

对模板应用 `exists_canonical_faces`。把得到的部分着色补成全着色 \(\psi\)，再定义

\[
E(H)=\{e:\ |e|=k,\ \text{由 }\psi\text{ 给出的边面元组属于 }P\}.
\]

这正是可执行定义 `P.graphOfFaceColours ψ`，并自带指定的 \(P\)-面着色。补色所需的原颜色由 palette 障碍条件推出：若 \(P\) 没有允许元组，则它可以映入根删除类中的空关系 palette，与假设矛盾。

现在任取根／数据标签 \(\eta\)。Ramsey 副本产生一个只依赖原颜色的函数 \(\rho\)。根标签判据给出两个可能：

- 某个允许元组重复根标签。对应的元组块成为 \(H\) 的一条真实边，其两个不同面重复该根标签。
- 某个输入图的 face palette 映入数据子 palette。对应的图块给出到 \(H\) 的实际嵌入，全部边面都标为数据标签。

`Palette.exists_face_realization` 完成这一构造，并证明输出图有边。`KGraph.RepeatedRoot` 和 `KGraph.AllStarCopy` 表达的都是实际无序面和图嵌入，因此所得二分不依赖任何后续选择的宿主顶点顺序。

## 4. 为什么能排斥任意顺序下的目标着色

假设 \(H\) 在某一顺序下具有 \(T\in\mathscr C_q\) 的面着色。将 \(T\) 的根标签拉回到 \(H\) 的全部面：

- 重复根分支违反 \(T\) 的 `NoRepeatedRoots` 条件。
- 全数据副本分支给出某个输入图到 \(H\) 的实际嵌入。把宿主顺序拉回到该输入图，其边面得到 \(T-R\) 中的颜色，进而得到相应的面着色，违反数据 palette 的 deficient 条件。

第二步需要给不属于任何源边的面也定义颜色。`FaceColouring.exists_restrictEdgeFaces` 从输入图的一条实际边取得数据颜色，然后完成这些面上的赋值。这样同时保留整个顶点集和全部面，包括孤立点涉及的面。

`KGraph.not_faceColouring_any_order_of_rootFace_dichotomy` 给出这一任意顺序排斥结论；`Palette.exists_face_compiler` 将它与实际构造合并。

## 5. 有效搜索与有限检查

结构存在性建立后，可以直接枚举输出图的全体面着色。`Hypergraph/FaceLabelDecision.lean` 给出根重复、全数据副本和全标签二分的可执行判定。全数据副本的判定枚举实际顶点函数，并检查单射性、保边性和边面标签。

`Palette.faceRealizationTest F P q n ψ` 同时检查生成图有边及全标签二分；`faceRealizationCandidates` 枚举给定 \(n\) 的全部成功着色；`firstFaceRealizationSize` 从 \(n=0\) 开始查找第一个成功规模。存在性定理提供终止证明，实际测试只涉及有限集合、函数和自然数运算。

`Palette.searchFaceRealizationColours` 在首次成功规模的候选集中选取编码最小的实际着色。最终的 `FinitePalette.faceCompilerOrder`、`faceCompilerColours` 和 `faceCompiler` 分别返回规模、着色和生成图，输入只是编码后的有限 palette、禁用族及实现引理的原有条件。`faceCompiler_search_terminates` 在内部使用已经证明的 Ramsey 实现，调用者无需提供搜索终止或 Ramsey 存在性假设。`faceCompiler_properties` 对同一个计算结果证明上述全部性质；`faceCompiler_not_faceColouring_any_order` 还允许目标使用任意有限颜色类型。

`verification/Phase11FiniteChecks.lean` 包含独立执行例和 Lean 内核证明例，检查：

- 四个顶点、一条三元边和一个孤立点，确有六张二元面及二十四个顶点顺序；删点元组按预定顺序排列。
- 三张非边面保留独立颜色选择，所以到指定三色元组 palette 的实际同态数为 \(3^3=27\)。
- 空源、空目标、空数据颜色集、零根数和重复根标签分别按定义处理。
- 对 \(k=2,q=0\) 和允许元组 \((0,0)\) 的单色 palette，单条边作为输入时，实际最小成功规模为 \(2\)；给输入额外添加一个孤立点后，最小规模为 \(3\)。后一个例子直接检查搜索中的副本保持整个源顶点集。
- 极小实例的 palette 障碍假设本身有证明，并实际调用 `exists_face_compiler`；规范化 Ramsey 定理也在空颜色、零面维数和空顶点集上实例化。
- 对单边输入执行最终 `FinitePalette.faceCompiler`，检查返回的规模与实际边数，而不另行提供搜索成功见证。

验收结果以 `verification` 中的报告为准。全工程模块数、审计目标数和构建结果见 `final-summary.json`、`build-results.json`；完整传递依赖的 Lean 内核重放见 `kernel-replay.json`。执行例与定理证明分开，数值输出不承担证明角色。

## 6. 原稿与接口对应

下列名称均位于 `SingletonTransfer` 命名空间。

| 原稿中的一步 | 关键 Lean 接口 |
|---|---|
| 枚举禁图的所有顶点顺序 | `Palette.FaceFamily.palette`、`deficient_iff_no_colouring_any_order` |
| 根标签与根类同态的判据 | `Palette.exists_rootClass_hom_iff_rootLabelling` |
| 保序、保色且保空色的单色 Ramsey 扩张 | `Ramsey.exists_ordered_face_ramsey` |
| 按所有原颜色统一新标签 | `Ramsey.exists_canonical_faces` |
| 三类块组成的有限模板 | `Palette.FaceTemplate.exists_template` |
| 实际生成图和全部标签的二分 | `Palette.exists_face_realization` |
| 任意宿主顺序下的目标排斥 | `KGraph.not_faceColouring_any_order_of_rootFace_dichotomy` |
| `fu-lem:face-compiler` 总结论 | `Palette.exists_face_compiler` |
| 有限判定与最小规模搜索 | `Palette.faceRealizationTest`、`firstFaceRealizationSize` |
| 可执行输出及完整正确性 | `FinitePalette.faceCompiler`、`faceCompiler_properties` |

这一阶段完成一般 palette 障碍的面着色实现。ordinary 密度转移已在第十阶段完成；uniform 密度与面着色 deficient 类容量的接口、uniform 和 vertex–pair 主定理、同步有理转移与 cherry 分支仍是后续工作。多项式变换的进一步逆公式与代数结论，以及应用中引用的外部基准密度定理，也保持各自的后续任务范围。
