# 第二十六阶段：改动后真实边界上的源正则性与统一加层

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li、Xizhi Liu

本阶段接通第二十五阶段留下的具体连接：源颜色可以先在旧体系上修复为正则；低层换成另一字母表的近似体系后，通过兼容局部解码和真实细边界的体积下界，将源正则性传到实际用于下一秩的边界。随后同一次加层构造共同给出正则性、近等分、profile balance、新秩精确商余大小和实际解码错误界。

另已证明真实最终 hierarchy 的每个中间截断满足精确的累计 balance 预算。完整宿主适配的有界构造和最终参数相互依赖尚未闭合，本阶段不宣称完整 uniform 密度等式已经证明。

## 1. 旧边界、解码边界和细边界必须区别

设旧体系为 `P : Labeling V s a`，新体系为 `Q : Labeling V s b`，局部解码器为

```lean
D : ∀ Y : ↥(completeFaces (I := I) s),
  Profile Y.val s b → Fin (a Y.val.card)
```

固定新 profile `p` 和一个实际面 `X`。使用第二十五阶段已经实际构造的 `decodeProfile D` 与 `Q.decode D`，三个边界为

\[
\begin{aligned}
\Omega&=\operatorname{lowerDomain}(P,\operatorname{decodeProfile}(D,p),X),\\
\Omega_d&=\operatorname{lowerDomain}(Q.\operatorname{decode}D,
       \operatorname{decodeProfile}(D,p),X),\\
\Omega'&=\operatorname{lowerDomain}(Q,p,X).
\end{aligned}
\]

逐子面的实际解码错误率为 \(\eta_Y\) 时，证明了

\[
|\Omega\triangle\Omega_d|
\le \left(\sum_{Y\subsetneq X}\eta_Y\right)N_X,
\qquad
|\Omega'\setminus\Omega|
\le \left(\sum_{Y\subsetneq X}\eta_Y\right)N_X,
\]

其中求和只包含该体系选定的真子面，\(N_X\) 是 `LocalVertices V X` 的实际赋值总数。第二式由真实包含关系 \(\Omega'\subseteq\Omega_d\) 得到。

这些结论没有推出 \(\Omega'\) 与 \(\Omega\) 的体积接近。新细边界可以只占旧边界很小的一部分。`DecodedBoundaryEdits` 对实际 `relation` 也给出相同形式的解码对称差和单向泄漏预算；其体积稳定性结论只用于 decoded coarse 边界。

## 2. 直接在新实际密度处传递正则性

通用端点 `RegularOn.edit_ambient_at_density_of_count_budget` 从以下实际数量出发：

\[
A=\delta|\Omega|+|\Omega'\setminus\Omega|
  +|(E\triangle F)\cap\Omega'|.
\]

旧源 \(E\) 在旧边界上以密度 \(d\in[0,1]\)、误差 \(\delta\ge0\) 正则。若测试族与旧边界求交后保持封闭，且新边界本身是允许测试，则每个新边界内测试的旧中心 discrepancy 至多为 \(A\)。将整个 \(\Omega'\) 作为测试，又得到

\[
|d-\operatorname{dens}_F(\Omega')|\,|\Omega'|\le A.
\]

因此改为新实际密度后的 discrepancy 至多为 \(2A\)。对任意 \(\varepsilon>0\)，充分条件是

\[
2A\le\varepsilon^2|\Omega'|.
\]

它给出 \(F\) 在 \(\Omega'\) 上按其**新实际密度**计算的 \(\varepsilon\)-正则性。证明允许旧边界为空；新边界非空是明确前提。没有额外要求 \(\delta<1\) 或 \(\varepsilon\le1\)。

若所有数量按整个面赋值空间归一化，新边界体积至少为 \(\rho N_X\)，边界泄漏至多为 \(\beta N_X\)，源改动至多为 \(\mu N_X\)，相应充分条件为

\[
2(\delta+\beta+\mu)\le\rho\varepsilon^2.
\]

`regularOn_decoded_fine_boundary_at_density` 将这一步接到上述真实层次边界；`regularOn_colour_on_decoded_relation` 则把结果写成下一秩构造直接使用的过滤颜色形式。实际面测试与旧边界求交仍使用相同的测试数 `q`。

## 3. 同一实际输出的统一加层

`exists_decoded_balanced_rank_extension_bound` 先固定新字母表 `b`、目标秩误差 `δ`、旧 balance \(\sigma<1\) 和输出 balance \(\sigma'\)。要求 \(r\ge1\)、\(c,q>0\)、\(b_1=1\)，其余使用中的字母表大小为正，旧层目标误差非负、新层目标误差为正，并满足新增秩的明确 balance 预算

\[
\sigma+\binom{|I|}{r+1}\delta_{r+1}
|\operatorname{Profile}(I,r+1,b)|\le\sigma'.
\]

在这些条件下选择源容差 \(\varepsilon>0\) 与类大小阈值 \(N_0\)。随后接受所有等大、类大小至少为 \(N_0\) 的实际顶点类、任意旧字母表 `a`、旧体系 `P`、新前缀 `Q`、兼容解码器 `D` 和实际源颜色。

`Q` 的已有 profile balance 直接供应每个实际局部关系的体积：

\[
|\operatorname{relation}(Q,p,X)|
\ge\rho\,N_X,
\qquad
\rho=\frac{1-\sigma}{|\operatorname{Profile}(I,r,b)|}.
\]

这不需要重新使用旧层当前误差的计数预算。对所有新秩面要求

\[
2\left(\delta_{\rm old}+
\operatorname{lowerLabelEditSum}(\eta,e)\right)
\le\rho\varepsilon^2.
\]

源正则性由旧 `P` 传到 `Q` 的真实边界后，调用实际颜色近似构造，得到同一个 `R : Labeling V (r+1) b` 及实际 decoder，同时满足：

- `R.truncate = Q`，全部已有标签精确保留；
- `RegularCells R`、`ApproxEquitableCells R`、`BalancedProfiles R σ'`；
- 每个新秩颜色在其实际边界内具有精确商余目标大小；
- 每个实际边界内的颜色解码错误至多为 \(2c/b_{r+1}\) 倍边界大小；
- 整个实际面的解码错误仍是同一比例，没有乘上 profile 数。

`exists_uniform_decoded_rank_extension_bound` 进一步统一源误差与逐面解码误差。设 \(C\) 为旧前缀选定面的总数，可明确取

\[
\tau=\frac{\rho\varepsilon^2}{2(C+1)}>0.
\]

只要旧源颜色达到 \(\tau\)-正则、每个实际旧面解码错误率至多为 \(\tau\)，上述全部细边界预算自动成立。该 \(\tau\) 先于旧字母表 `a` 和全部实际数据选择，但仍在新字母表 `b` 之后选择。

## 4. 将实际宿主修复接入同一个新层

`RepairedRankExtension` 从一个捕获原低层体系的实际面分划 `A` 出发。旧源使用具体颜色函数 `A.repairCellLabels`，其正则性由实际宿主修复定理证明，调用方不必额外假定修复源正则。

若每个实际面上的全部坏颜色赋值质量至多为 \(\nu N_X\)，则实际修复改动至多为同一个数。该源经过上述细边界传递和加层后，输出 `R` 及 decoder 对原始颜色的全局错误率至多为

\[
\nu+\frac{2c}{b_{r+1}}.
\]

这里的 \(\nu\) 按整个实际面归一化。因此，逐 fine 边界的相对解码错误仍对修复后的源陈述；没有将全局修复错误误写成每个细边界内的同一相对错误率。新秩正则性、近等分、balance、整数大小和这些错误预算均属于同一个实际输出 `R`。

输入中仍有一个已满足正规性、balance 和解码误差要求的新前缀 `Q`；本定理不声称同时选出与其复杂度自洽的捕获分划 `A`。

## 5. 所有中间层的累计体积不变式

`HierarchyBalanceIteration` 针对同一个真实最终体系 `Q : Labeling V s a`，证明 profile 截断的满射，并将实际正则性传给每个截断。设初始前缀 \(Q_{\le r}\) 已有 balance 误差 \(\sigma\)。则每个 \(r\le t\le s\) 的真实中间截断具有误差

\[
\sigma+\sum_{j=r+1}^{t}
\binom{|I|}{j}\delta_j\,
|\operatorname{Profile}(I,j,a)|.
\]

这里严格只累计新加入的秩；初始前缀已有的误差没有再次支付。若最终累计预算不超过 \(\sigma'<1\)，则所有中间截断的全部完整 profiles 均非空，且同时满足

\[
(1-\sigma')\frac{N}{L_t}
\le|F_{Q_{\le t}}(p)|
\le(1+\sigma')\frac{N}{L_t},
\quad
L_t=|\operatorname{Profile}(I,t,a)|.
\]

给定最终 `a` 后，`exists_hierarchy_balance_errors` 构造所有新增秩的正误差，逐秩不超过任意请求的正上限，同时保持所有旧秩误差原值，并一次满足每个中间前缀的累计预算。

## 6. 尚未消除的参数依赖

本阶段正确的选择次序包括

\[
(r,c,q,I,b,\delta,\sigma,\sigma')
\longrightarrow(\varepsilon,\tau,N_0)
\longrightarrow\text{全部实际输入}.
\]

真实细边界体积 \(\rho\) 仍取决于最终前缀字母表 `b`。若先选源误差，再做宿主正则化，正则化输出又改变 `b`，则不能直接把这一顺序循环套用。第二十五阶段随机颜色拆分的源误差独立于后选测试数和体积，并没有消除本阶段正则性切片所需的 \(\rho\)。

原稿 `fc-sec:higher-singleton-complex-extraction` 需要针对任意误差函数，在最终完整参数向量处满足误差要求，并且先选统一复杂度和宿主阶数阈值。当前还缺联合有界构造，随后才能完成实际宿主到最终 reduced 对象的整合和完整 uniform 密度等式。

可继续研究的具体方向是以粗分划复杂度作为最终输出参数，细分划作为构造见证，通过能量稳定性与实际颜色重平衡，把改动预算和最终目标误差的选择分开。该方向仍需新证明，不在本阶段完成范围内。

## 7. 一个核验边界条件必要性的实际反例

`verification/Phase26BoundaryChecks.lean` 构造三个各含四个顶点的类。旧体系所有面只有一色，新体系给二元面使用二色标签；解码器恒取唯一旧色，因此每个实际面的解码错误都严格等于零。

某个完整新 profile 的顶层细边界只有两个赋值，而对应旧边界有六十四个。宿主关系取细边界内的一个赋值：

\[
|\Omega|=64,\quad |\Omega'|=2,\quad |E|=1,
\qquad d_\Omega=1/64,\quad d_{\Omega'}=1/2.
\]

旧边界上甚至对任意子集测试都满足误差 \(1/4\) 的实际密度正则性。新细边界上取这个单点作为测试，则在新实际密度 \(1/2\)、相同误差 \(1/4\) 下正则性失败。该单点确实是一个合法的 `FaceTest 1`，由另一个实际二元面体系构造，并非扩大测试族后得到的伪反例。

全部有限集合计数、零解码错误、实际密度和正则性失败都由 Lean 证明。它检验的是“零解码错误加旧正则性”不足以直接推出细边界正则性；不声称反驳附带完整新低层正规性和充分体积预算的定理。

## 8. 源码入口与核验

全部数学模块位于 `SingletonTransfer/Regularity`：

| 模块 | 主要作用 |
|---|---|
| `DecodedBoundaryEdits.lean` | 跨字母表的实际解码边界错误与细边界单向泄漏 |
| `DecodedBoundaryRegularity.lean` | 按新实际密度的正则性传递及真实修复颜色接口 |
| `DecodedRankExtension.lean` | 在已解码的新前缀上完成同一实际加层，明确容差选择顺序 |
| `RepairedRankExtension.lean` | 实际宿主修复、加层和原始颜色总误差的组合端点 |
| `HierarchyBalanceIteration.lean` | 每个真实中间截断的累计 balance、正体积及误差族选择 |

统一编译、公开声明审计、陈述检查、有限反例核验和空环境内核重放的最终结果记录于 `verification/phase26-audit-summary.json` 与 `verification/final-summary.json`。计数和缓存复用均以实际源码及编译产物哈希为依据。

## 9. 下一步可复用的接口和仍需证明的最小连接

本节是经源码核对的接续计划，不是本阶段新增定理的完成声明。目标是固定粗分划作为输出，让细分划承担构造见证的作用。

已有接口包括 `exists_label_rebalance`（`LabelRebalance.lean`）、`RandomSplit.exists_prescribed_split_test_counts`（`PrescribedCellSplit.lean`）、`RandomSplit.discrepancyOn_of_packed_counts`（`ColourApproximationRegularity.lean`）、`ComplexPartition.Labeling.Refines.sum_cast_card_inter_fiber_eq`（`ComplexRefinementFibers.lean`）以及 `mean_abs_average_change_le_of_gap`（`EnergyTransfer.lean`）。它们分别供应确定性整数改色、指定运输矩阵的逐行随机拆分、颜色计数到 discrepancy、真实粗细纤维的精确计数汇总、以及从能量差控制加权平均密度变化。

首先需要同名颜色的近对角整数运输端点。若旧色大小为 \(m_i\)，目标整数大小为 \(n_i\)，且两者总和均为 \(N\)，希望构造保持测试计数控制的新颜色，使实际改色数至多

\[
\tfrac12\sum_i|m_i-n_i|.
\]

可先用确定性 rebalance 取得运输矩阵，再按同一矩阵重新随机拆分。非对角运输质量已经确定，因此随机测试误差只进入 discrepancy 预算，不必进入实际改色预算。现有 packed splitting 自行选择带 decoder 的运输矩阵，不能直接替代这个保持同名颜色的端点。

其次，任意实概率向量 \((p_i)\) 需要整数目标舍入接口：\(\sum_i n_i=N\)，且每个 \(|n_i-p_iN|\le1\)。由此每个细胞的改色代价可控制为

\[
\frac N2\sum_i|d_i^{\rm fine}-p_i|+\frac c2,
\]

将每个新色密度移向指定粗密度的额外 discrepancy 至多为一个点。若需要粗边界上的每色总数也精确保留，还须证明同时保持行列和的矩阵舍入；单个概率向量舍入并不自动给出这一性质。

最后需要互不相交细胞的 discrepancy 汇总端点。对于实际分割 \(\Omega=\bigsqcup_b\Omega_b\)，若每个细胞上对测试交集有误差 \(\varepsilon_b\)、中心 \(d_b\)，那么充分预算应为

\[
\sum_b(\varepsilon_b+|d_b-d|)|\Omega_b|
\le\varepsilon|\Omega|.
\]

这个预算应直接给出粗边界上中心 \(d\)、误差 \(\varepsilon\) 的 discrepancy。它使用不交细胞的精确计数求和，不应付测试并集包含排除产生的额外因子。真实 `Refines` 纤维的计数基础已经有证明；对应 discrepancy 及 regularity 的完整端点仍待新增。

这些接口完成后，还需用实际细分复杂度界和阶数阈值统一处理舍入总量、过小细胞及坏细胞，最后接入多层有界能量停止构造。仅有上述局部接口仍不足以宣称完整加强正则性存在性。

## 10. 本次最终核验记录

本阶段新增 **5 个数学模块、903 行 Lean 源码、24 个定理**。统一验证覆盖 **395 个模块、54,621 行源码、2,068 项主要声明公理审计和 2,076 项陈述查询**，编译零警告。本轮从源码编译五个新模块和更新的总入口，复用其余 389 个源码及产物哈希均匹配的数学模块。一个实际层次反例通过内核检查；全部主要声明及其传递依赖通过独立空环境 Lean 内核重放。证明空缺、自定义公理、`native_decide` 和不安全证明声明均为零。最终记录见 `verification/phase26-audit-summary.json`。
