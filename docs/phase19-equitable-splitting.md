# 第十九阶段：实际等分与正则拆分

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

## 主要结果

本阶段完成把一个实际 cell 等分成若干正则小块的存在性证明。构造保留全部原有点，块的大小由商余数精确规定，误差对所有允许的实际 face 测试同时成立。

最终入口是
`SingletonTransfer.Regularity.RandomSplit.exists_equitable_regular_face_split_bound`。

固定有限有序指标集 \(I\)、\(k\ge1\)、拆分数 \(q\ge1\)、测试并的数量 \(s\)，以及 \(\theta,\rho>0\)。存在一个整数 \(N\)，使下述结论对所有后来选定的数据成立：

\[
n\ge N,\qquad |V_i|\le n,\qquad
e\in\binom Ik,\qquad E\subseteq\Omega\subseteq\prod_{i\in e}V_i,
\qquad |\Omega|\ge\rho n^k.
\]

其中 \(N\) 的选择先于 \(n,V,e,E,\Omega\)，也先于下面的 \(d,\delta,\gamma\)。若 \(E\) 在 \(\Omega\) 上对 `FaceTest s e` 是 \((d,\delta)\)-正则的，且

\[
0\le d\le1,\quad \delta\ge0,\quad \gamma>0,
\qquad (q+2)\theta+\frac{\delta}{q}\le\gamma^2,
\]

则存在实际标签映射 \(\chi:E\to\{0,\ldots,q-1\}\)。令 \(E_c\) 为其纤维，有：

1. 各 \(E_c\) 是原始顶点指派空间中的实际有限子集，互不相交且并为 \(E\)。
2. 前 \(|E|\bmod q\) 块大小为 \(\lfloor |E|/q\rfloor+1\)，其余块大小为 \(\lfloor |E|/q\rfloor\)。
3. 每个允许的测试 \(B\subseteq\Omega\) 都满足
   \[
   \left||E_c\cap B|-\frac{|E\cap B|}{q}\right|
   \le(q+2)\theta|\Omega|.
   \]
4. 每个 \(E_c\) 在同一 \(\Omega\) 上是目标密度 \(d/q\)、误差 \(\gamma\) 的正则关系。

输入 \(E=\varnothing\) 包含在定理中。若另有 \(q\le|E|\)，`cells_nonempty_of_equitable_sizes` 保证所有块非空。目标密度 \(d/q\) 是正则性定义中的目标；有限块的实际密度允许该定义所规定的误差。

例如 \(q=2\)、\(\delta=1/100\)、\(\theta=1/1000\)、\(\gamma=1/10\) 满足预算，因为 \(4/1000+1/200=9/1000\le1/100\)。若旧目标为 \(1/a\)，拆分后的目标就是 \(1/(aq)\)。

## 证明链

### 1. 先随机分配

对实际有限集合 \(E\) 中每个点独立、均匀地选择一个颜色。固定颜色和测试 \(B\)，计数的期望为 \(|E\cap B|/q\)，改变一个点的颜色对计数的影响至多为一。已有的有界差分定理因此给出双侧尾界。

对有限测试族 \(T\)，同时控制所有颜色、所有测试以及各块大小的充分条件是

\[
2q(|T|+1)\exp\!\left(-\frac{2\eta^2}{|E|}\right)<1.
\]

`exists_split_test_counts_and_sizes` 从这个已证明的概率估计构造一个同时满足条件的实际着色。空源集合单独精确处理，不在零分母处应用概率定理。

### 2. 再调整到精确大小

`exists_label_rebalance` 接受任意有限标签集和总和正确的整数目标。它在每个旧纤维中保留尽可能多的点，只重新分配超额部分。实际改动数不超过

\[
\sum_c\max\{|E_c|-n_c,0\}.
\]

商余目标距平均值至多一。因此，若每个旧块距平均大小至多 \(\eta\)，达到精确等分所需的改动数至多 \(q(\eta+1)\)。每个测试的计数变化又至多等于实际改动数，故调整后的总计数误差至多

\[
\eta+q(\eta+1)=(q+1)\eta+q.
\]

这一估计同时适用于全部颜色，不为每个测试再分别付一次改动代价。

### 3. 选取统一规模下界

`FaceTestCount` 直接枚举构成实际 face 测试的有限见证。若 \(|V_i|\le n\)，则不同测试数至多为

\[
2^{s\binom{|I|}{k-1}n^{k-1}}.
\]

取 \(\eta=\theta|\Omega|\)。因为 \(|E|\le|\Omega|\) 且 \(|\Omega|\ge\rho n^k\)，浓度尾界至多为

\[
\exp(-2\theta^2\rho n^k).
\]

`SplitSizeBounds` 证明，一个只依赖固定参数的线性截断条件能令测试数乘以尾界小于一，并同时保证 \(q\le\theta|\Omega|\)。这吸收了整数调整的常数项，得到最终的 \((q+2)\theta|\Omega|\) 计数界。

### 4. 回到正则性

每块相对目标 \(d/q\) 的 discrepancy，是拆分计数误差加上旧 discrepancy 的 \(1/q\)。原正则性给出至多 \(\delta|\Omega|\) 的旧 discrepancy，因此每块的 discrepancy 至多

\[
\left((q+2)\theta+\delta/q\right)|\Omega|.
\]

上面的平方预算再把它转换成误差 \(\gamma\) 的正则性。

## 配套结果

### 正则性的改动与切片

`RegularityEdits` 从实际对称差计数证明：改变至多 \(\eta|\Omega|\) 个点时，在大小至少 \(\varepsilon|\Omega|\) 的测试上，密度改变量至多 \(\eta/\varepsilon\)。目标密度平移的绝对值直接加入误差预算。

`RegularitySlicing` 处理实际环境的限制 \(\Omega'\subseteq\Omega\)。若 \(|\Omega'|\ge\alpha|\Omega|\)，相同目标的标准误差为 \(\delta/\alpha\)。若 \(\Omega'\) 本身是允许测试且 \(\delta\le\alpha\)，以新环境的实际密度为目标可用

\[
\max\{\delta/\alpha,2\delta\}.
\]

更换环境的接口还明确要求新测试与旧环境相交后属于旧测试族。上述限制环境的结论和拆分关系 \(E\) 的结论分别证明。

### 在旧标签内部取等大小完整块

`EqualSizeChunks` 把实际集合 \(S\) 切成 \(\lfloor |S|/h\rfloor\) 个大小恰为 \(h\) 的完整块，以及大小恰为 \(|S|\bmod h\) 的实际余集。`exists_label_chunks` 同时对所有旧标签执行这一步：每块仍包含在其旧纤维中，全部块互不相交，与总余集一起覆盖整个空间。

若旧标签数为 \(c\)，\(h>0\)，则总余集大小至多 \(c(h-1)\)。每个旧纤维中的余量也保留精确模运算等式。这个分块接口本身是有限集合分割；正则等分使用前述随机分配及调整构造。

## 模块与检查

| 内容 | 模块 |
|---|---|
| 规定大小、精确调整、商余目标 | `PrescribedLabels`、`LabelRebalance`、`EquitableLabels` |
| 实际完整块与旧标签细分 | `EquitableChunks`、`LabelChunks` |
| 随机着色、实际纤维、正则性传递 | `RandomCellSplit`、`RandomCellSplitSets`、`RandomCellSplitRegularity` |
| 对称差、标签改动、环境切片 | `RegularityEdits`、`LabelEditBounds`、`RandomCellSplitEdits`、`RegularitySlicing` |
| 实际测试数与统一规模 | `FaceTestCount`、`SplitSizeBounds` |
| 精确等分与统一正则存在性 | `BalancedCellSplit`、`EquitableFaceSplit` |

本阶段检查位于 `verification/Phase19*Checks.lean`，覆盖非整除的精确目标、点数少于颜色数、空源与空标签、最小改动实例、旧纤维内完整块和余集、实际颜色计数及期望、单坐标影响、切片与改动预算、实际 face 测试数、数值尾界，以及统一三元正则拆分和一维边界情形。最新审计记录见 `verification/final-summary.json` 和 `verification/phase19-finite-checks.json`。

本轮新增 16 个数学模块、1,981 行源码和 113 个公开声明。统一编译检查了 310 个模块；1,451 项主要声明通过公理审计与空内核重放，1,459 项陈述查询和 44 个内核例全部通过，零警告。原有 293 个数学模块以匹配源码和产物哈希的方式复用，新模块及总入口共 17 个模块重新编译。证明空缺、自定义公理、`native_decide`、不安全证明声明均为零。

## 下一步衔接

本阶段提供可以直接调用的单层等分正则拆分。下一步将它与已有的多层标签细分、粗细密度保持、profile 计数结合，构造边界兼容且具有指定倒数密度的完整多层分划，并把误差函数放到要求的最终参数处。随后还需组装实际宿主到 reduced 对象的桥，以及顶层误差先于低层密度选取的强嵌入。完整 uniform 密度等式的状态仍为待闭合。
