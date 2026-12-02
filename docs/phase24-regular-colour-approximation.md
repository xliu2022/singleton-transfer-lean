# 第二十四阶段：正规颜色的等分近似与实际逐层扩展

论文：**From forbidden families to single forbidden hypergraphs**  
作者：**Heng Li, Xizhi Liu**

本阶段完成了一个此前缺少的构造步骤：给定实际低层边界上一组按各自真实密度正则的旧颜色，可以构造具有同一倒数目标密度、精确商余大小的新颜色，并用一个解码函数恢复绝大多数旧颜色。新颜色数可以在随后要求的正规误差之前选定；旧颜色需要达到的误差和顶点类规模阈值随后给出，仍先于全部实际宿主数据。

这一构造已经接入真实的多层标签体系：在各个局部低层 profile 上分别处理旧颜色，再把新标签拼成一个新层，所有原有低层标签精确保留。此外，本阶段证明了近等分体积在小改动下的双边稳定性，以及顶点类细化后重复父类型的实际赋值质量界。

完整的宿主适配加强正则性仍需将这些步骤放入有界的多层近似与正则化循环，使误差函数在最终输出参数处满足要求。实际宿主到最终 reduced 对象的组装及完整 uniform 密度等式也仍待完成。

## 1. 为什么需要重新分配颜色

宿主正则化产生的颜色通常具有不同的实际密度。分别把每个旧颜色切成相同数量的小块，会保留这些密度差异；所得新块的密度一般不同，不能直接作为统一标签数对应的倒数密度 cells。

现在允许一个新颜色从若干旧颜色中取点。设实际边界为有限非空集合 \(\Omega\)，大小为 \(N\)，旧标签为

\[
f:\Omega\longrightarrow[c],\qquad E_i=f^{-1}(i).
\]

给定新颜色数 \(M>0\)，目标大小为

\[
n_j=\left\lfloor\frac NM\right\rfloor+
\mathbf 1_{\{j<N\bmod M\}}.
\]

`ColourPacking` 构造实际的整数矩阵 \(w_{ij}\) 和解码函数
\(\operatorname{decode}:[M]\to[c]\)，满足

\[
\sum_jw_{ij}=|E_i|,
\qquad \sum_iw_{ij}=n_j,
\qquad
\sum_{i,j:\operatorname{decode}(j)\ne i}w_{ij}
\le c\left(\left\lfloor\frac NM\right\rfloor+1\right).
\]

矩阵是真实整数运输量，零大小旧颜色也被保留。将每个旧颜色中的点分配到这些新颜色后，解码错误就是上述非匹配矩阵项的总和。`PackedCellSplit.card_changedLabels_decode_eq` 证明这一精确计数关系。

## 2. 按指定整数大小拆分，并保留全部测试计数

`WeightedCellSplit` 允许每个颜色有自己的抽样概率。对旧颜色 \(E_i\)，选择第 \(j\) 个新颜色的概率为

\[
\frac{w_{ij}}{|E_i|}.
\]

每行概率的总和为一。随机分配同时控制有限测试族中的计数及各颜色自身大小；随后用实际改标签把大小调整到精确的 \(w_{ij}\)。若随机计数容差为 \(\eta\)，每行的最终测试误差至多为 \((M+1)\eta\)。空旧颜色无需浓度前提。

`exists_packed_split_test_counts` 将这些逐行拆分拼成实际标签
\(g:\Omega\to[M]\)，并对所有给定测试 \(B\) 证明

\[
\left|
|g^{-1}(j)\cap B|-
\sum_i\frac{w_{ij}}{|E_i|}|E_i\cap B|
\right|
\le c(M+1)\eta.
\]

各新颜色大小恰为 \(n_j\)，实际解码错误仍满足第一节的整数界。所用有限浓度条件为：对每个非空 \(E_i\)，

\[
2M(|\mathcal T|+1)
\exp\!\left(-\frac{2\eta^2}{|E_i|}\right)<1.
\]

这里 \(\mathcal T\) 是测试索引集；额外的一项同时控制每种颜色的自身大小。`PrescribedCellSplit` 处理任意指定整数目标，`PackedCellSplit` 把它与整数颜色运输合并，没有另设一个未证明的拆分存在性前提。

## 3. 从旧实际密度得到统一的新密度

假设每个旧颜色在 \(\Omega\) 上、以自己的实际密度
\(d_i=|E_i|/N\)、误差 \(\delta\ge0\) 正则。`RegularOn.discrepancyOn` 给出每个允许测试上的绝对误差至多 \(\delta N\)，包括小于正规性测试门槛的测试。

关键等式为

\[
\frac{w_{ij}}{|E_i|}\,d_i=\frac{w_{ij}}N.
\]

它在 \(E_i=\varnothing\) 时也成立，因为相应整数运输量为零。对旧颜色求和，右边恰为 \(n_j/N\)。所以旧颜色本来不同的密度消去，得到新颜色在目标 \(n_j/N\) 上的 discrepancy 界

\[
\bigl[c(M+1)\theta+c\delta\bigr]N,
\qquad \eta=\theta N.
\]

精确等分目标满足 \(|n_j-N/M|\le1\)。因此将目标从 \(n_j/N\) 改为 \(1/M\)，在任意 \(B\subseteq\Omega\) 上只增加至多一个点的误差。

最终通用端点为

```lean
RandomSplit.exists_equitable_colour_approximation_regular
```

除上述旧正则性和有限浓度条件外，输入为

\[
\theta\ge0,\quad\gamma>0,\quad1\le\theta N,
\qquad
c\bigl((M+1)\theta+\delta\bigr)+\theta\le\gamma^2.
\]

输出实际的 \(g\) 和 \(\operatorname{decode}\)，并同时证明：

- 每个新颜色大小恰为 \(n_j\)；
- 实际解码错误至多为 \(c(\lfloor N/M\rfloor+1)\)；
- 每个新颜色在原边界 \(\Omega\) 上以目标密度 \(1/M\)、误差 \(\gamma\) 正则；
- 若 \(M\le N\)，则全部 \(M\) 个新颜色非空。

通用声明允许任意有限 ambient、任意由有限集合覆盖的测试族。测试族只须覆盖允许且包含在 \(\Omega\) 中的测试。

## 4. 颜色数先选，正规误差后给

`UniformColourApproximation` 将有限测试条件接到实际面测试。固定面阶数 \(k\ge1\)、旧颜色数 \(c>0\)、测试数、有限指标集和正边界体积参数 \(\rho\)。实际顶点类大小至多为 \(n\)，考虑满足

\[
|\Omega|\ge\rho n^k
\]

的任意实际边界。统一浓度阈值控制这个边界内所有非空旧颜色；不需要为每个旧颜色另设正密度下界。

对于已固定的新颜色数 \(M\) 和后给定的 \(\gamma>0\)，可以取

\[
A=c(M+2)+1,
\qquad
\delta_{\rm src}=\theta=\frac{\gamma^2}{2A}>0.
\]

上述误差预算随即成立。再选一个规模阈值，使有限浓度条件、取整预算和 \(M\le|\Omega|\) 同时成立。阈值先于所有实际顶点类、边界和颜色函数。

当 \(M\le|\Omega|\) 时，整数解码损失满足

\[
c\left(\left\lfloor\frac{|\Omega|}{M}\right\rfloor+1\right)
\le\frac{2c}{M}|\Omega|.
\]

`exists_divisible_colour_approximation_parameters` 进一步先选择 \(M\)。给定允许损失 \(\nu>0\)、下界 \(M_0\) 和整除常数 \(D>0\)，输出

\[
M\ge M_0,\qquad D\mid M,\qquad \frac{2c}{M}\le\nu.
\]

完整量词顺序是

\[
(k,c,M_0,D,\rho,\nu,\text{测试参数})
\Longrightarrow M
\Longrightarrow \gamma>0
\Longrightarrow \delta_{\rm src}>0,N_0
\Longrightarrow \text{所有实际顶点类、边界、旧颜色}.
\]

因此可以在已经知道 \(M\) 之后，按它选择任意小的输出误差 \(\gamma\)。最终实际解码损失不超过 \(\nu|\Omega|\)，同时保有精确等分、目标密度 \(1/M\) 的正规性和全部新颜色非空。

## 5. 写回实际多层体系

`ComplexPartition.exists_regular_equitable_rank_colour_approximation_bound` 将上面的构造应用于实际 rank extension。固定已有秩 \(r\ge1\)、各层字母表、测试数、已有误差以及新层所需的正误差，先给出源颜色误差 \(\delta_{\rm src}>0\) 和规模阈值。随后才接受等大小实际顶点类、旧体系 \(P\) 和每个新秩面上的旧颜色函数 \(f_e\)。

输入旧体系满足 `RegularCells`、`EquitableCells`，并保有明确的已有层计数预算

\[
\sum_{j=2}^{r}\binom{|I|}{j}\delta_j
\le\frac{1}{2|\operatorname{Profile}(I,r,a)|}.
\]

这个预算提供实际低层 profile 边界的统一正体积。旧颜色还须在每个非空的实际边界上按其实际密度达到 \(\delta_{\rm src}\)-正则性；这是调用此构造时提供的输入，不能由任意标签函数自动得到。

在每个面 \(e\) 的每个局部低层 profile 上应用第四节的构造，然后拼接新标签，得到实际体系 \(Q\)。定理证明

\[
Q.\operatorname{truncate}(r)=P,
\qquad Q.\mathrm{RegularCells},
\qquad Q.\mathrm{EquitableCells}.
\]

解码函数依赖于 \(e\) 的局部低层 profile 和新层颜色，不依赖于面外数据。令 \(M=a_{r+1}\)，在任意实际旧边界 \(\Omega\) 内，旧颜色与新标签解码结果不同的点数至多为

\[
\frac{2c}{M}|\Omega|.
\]

旧层标签完全保留。新层颜色的正规性和精确大小由实际拆分给出，再通过 `extend` 与原有各层组合。这个端点完成一次真实的加层，并保留输入体系的精确等分性质；它没有用一个抽象的“存在好加层”假设代替构造。

## 6. 近等分与 profile 双边体积的稳定性

原稿的计数使用倒数目标密度和近等分体积。工程中的精确商余 `EquitableCells` 是某些构造提供的较强性质，任意改色或顶点限制并不保持它。

`ApproxEquitableCells` 直接记录实际 cell 与其实际边界的大小关系：

\[
\left||P_p(X)|-\frac{|\Omega_p(X)|}{a_{|X|}}\right|
\le\varepsilon_{|X|}|\Omega_p(X)|.
\]

`RegularCells.approxEquitableCells` 从已有正则性推出这一性质，不需要另加计数预算，也不要求误差至多为一。空边界由 coherence 处理。

`BalancedProfiles` 则记录完整 profile 的双边体积。令全部赋值数为 \(N\)、profile 数为 \(L\)，其定义为

\[
\left||P^{-1}(p)|-\frac NL\right|\le\sigma\frac NL.
\]

若同一字母表上的实际标签改动在面 \(Y\) 上占比至多为 \(\eta_Y\)，已有 cylinder 计数给出每个 profile fiber 改动至多为 \((\sum_Y\eta_Y)N\)。因此

\[
\sigma+L\sum_Y\eta_Y\le\sigma'
\]

足以保持误差为 \(\sigma'\) 的 profile 双边体积。

`exists_balanced_hierarchy_edit_tolerance` 在
\(0\le\sigma<\sigma'<1\)、旧计数预算以及

\[
\delta_j<\frac{1-\sigma}{L}\varepsilon_j^2
\]

下，先于所有实际顶点类和 \(P,Q\) 选择共同改动容差 \(\theta>0\)。若每个实际面改动至多占 \(\theta\)，则 \(Q\) 同时满足目标误差 \(\varepsilon\) 的正规性、近等分、全部 profile 的
\((1\pm\sigma')N/L\) 体积界与非空性，以及每个实际边界上准确 \(a_j\) 个不同的非空颜色 cells。

这里的 counting budget 只由旧误差 \(\delta\) 支付。输出误差 \(\varepsilon\) 不必再次满足计数预算；其 profile 体积从旧体系沿实际改动传来。

已有双边 profile 体积还可以直接用于密度提取。若边密度至少为 \(D\)，低密度门槛为 \(\tau\ge0\)，实际异常质量至多为 \(\eta N\)，则

\[
\operatorname{fraction}(\text{保留 profiles})
\ge D-\left(\sigma+\tau+(1+\sigma)\frac{\eta}{1-\sigma}\right).
\]

`BalancedProfiles.retained_fraction_lower` 不再要求输出误差满足另一份 lower counting 假设。

## 7. 顶点细化后重复父类型的实际代价

顶点类细化允许多个新类来自同一个旧类。设父类型映射为 \(\tau:J\to I\)，新类为 \(W_j\)，且这些实际子类通过一个共同单射嵌入旧顶点的互不交并。

若新面上的父类型互不重复，`ParentCrossingFaces` 给出进入父面的实际赋值嵌入。关系和低层边界都等于旧关系与实际子类 box 的交，再沿此嵌入拉回。父类型互异在取子面时保持，因此在重复父类型的其他面上使用独立补全，不会改变这些良好面上的实际低层条件。

重复父类型的代价按实际顶点质量计算。令

\[
N=\left|\coprod_jW_j\right|,
\qquad b\ge\max_i\left|\coprod_{\tau(j)=i}W_j\right|.
\]

`ParentCollisionMass` 证明实际有序 \(k\)-元组中发生父类型碰撞的数量至多为

\[
\binom{k}{2}\frac bN N^k.
\]

对实际重复父类型的新面，将各面赋值体积求和得到

\[
k!\sum_{\substack{X\in\binom Jk\\\tau|_X\text{ 不单射}}}
\prod_{j\in X}|W_j|
\le\binom{k}{2}\frac bN N^k.
\]

精确的 \(k!\) 来自实际无序边及其全部不同排序。新类大小可以不同；若它们都等于 \(m\)，左边的体积和恰为坏面数乘 \(m^k\)。共同顶点嵌入还能用原父类大小上界控制 \(b\)，所以误差不随每个父类被分成多少个新类而人为放大。空保留顶点集以及秩零、秩一的边界情形也包括在证明中。

## 8. 对完整加强正则性还需组装什么

原稿 `fc-sec:higher-singleton-complex-extraction` 使用的加强正则性接收任意函数
\(r_{\rm reg}(\mathbf a)\) 和 \(\delta_{\rm low}(\mathbf a)>0\)，其输出必须在最终实际复杂度向量 \(\mathbf a\) 处满足这些函数。此前两级正则化的误差是在粗输出处求值，这个量词差别仍须在完整构造中处理。

本阶段的“先 \(M\)、后 \(\gamma\)”接口允许新层颜色数先固定，再按该颜色数选择任意小的目标误差；实际逐层构造又将它接回原有低层 labels。这两点提供了多层近似与正则化循环所需的局部操作。仍需证明整个有界循环的存在和参数安排，使全部秩、顶层宿主颜色、丢弃顶点与真实改动预算同时满足最终要求。

宿主提供的旧颜色正则性还要与这里的实际 lower-profile 边界对齐；同一输出上的顶层正则性和密度在历次修改中需要累计控制。最后再把真实异常质量、共同低层标签清理和已证明的强计数嵌入接入最终 reduced 对象。任意独立选择各面的完整低层 profile 可能在共享子面上不一致，最终 reduced 装配必须保持这项兼容性。

这些尚未完成的组装步骤没有作为本阶段定理的隐藏假设被消去。当前的完整 uniform 密度等式状态保持未闭合。

## 9. 模块与核验入口

| 已证明内容 | 模块或主要声明 |
|---|---|
| 任意概率的实际测试计数 | `WeightedCellSplit` |
| 任意指定整数目标及其正规性 | `PrescribedCellSplit`, `PrescribedSplitRegularity`, `PrescribedFaceSplit` |
| 整数颜色运输、解码及提前选取整除颜色数 | `ColourPacking`, `ColourPackingBounds` |
| 逐旧颜色拆分后的实际拼接与测试计数 | `PackedCellSplit` |
| 通用等分正规颜色近似 | `RandomSplit.exists_equitable_colour_approximation_regular` |
| 先选颜色数，再给输出误差的实际面端点 | `RandomSplit.exists_divisible_colour_approximation_parameters` |
| 保留旧低层 labels 的实际加层 | `ComplexPartition.exists_regular_equitable_rank_colour_approximation_bound` |
| 正规性蕴含实际近等分 | `ComplexPartition.RegularCells.approxEquitableCells` |
| 双边 profile 体积和正规性的统一改动容差 | `ComplexPartition.exists_balanced_hierarchy_edit_tolerance` |
| 子类的父映射、良好面上的真实关系限制 | `VertexRefinementClasses`, `ParentCrossingFaces` |
| 重复父类型的实际 tuple 和面赋值质量 | `ParentCollisionMass` |

表中声明均位于 `SingletonTransfer.Regularity` 命名空间。完整公共声明及历史对应保存在 [theorem-map.json](theorem-map.json)。

本阶段 focused checks 包括空边界、近等分与精确商余的区别、不要求输出误差重复支付 counting budget 的统一改动端点，以及一个含空旧颜色的实际非空颜色近似：32768个点被分成大小为10923、10923、10922的三个非空颜色，具有统一目标密度和明确的正规误差；浓度条件由内核中的指数函数不等式证明。

统一编译、公理审计、声明查询、源码扫描和空内核重放的最终统计由 `verification/final-summary.json` 及本阶段验证报告记录。
