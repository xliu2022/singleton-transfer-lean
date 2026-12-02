# 第三十阶段：实际顶点基例、父类重复面的层次补全与有损停止构造

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

## 1. 本阶段完成的范围

本阶段构造了实际有界的一元基例，并完成了一个完整的多秩补全定理：对于预先给定字母表和误差请求，只在一个对取子面封闭的面族上要求原标签正则，就能实际构造所有其余面，使同一个最终层次全局正则、近等分、profile 平衡，同时逐点保留该面族上的原标签。

这一结果已接到允许多个 child classes 来自同一 parent 的实际顶点限制。在无父类型碰撞的面上保持旧标签，在碰撞面上构造新标签；所有完整 profiles 都有实际实现，整个最终层次细化带常量碰撞标签的旧拉回层次。

能量方面，从一个明确的有界单步构造条件出发，现已实际构造有限停止三元组，并统一计入兼容解码和真实改色的损失。它不再接收预先给定的序列。仍需实现满足全部宿主正则化不变量的单步构造，不能把这一输入条件视为已完成。

## 2. 有界、等大、保色的真实 child classes

`ParentBlocks.exists_uniform_parent_blocks` 的参数顺序为

\[
(p,c,\rho)\longrightarrow K,T
\longrightarrow (D,\mathrm{order})\longrightarrow N
\longrightarrow (n,I,V,f).
\]

这里旧父类数至多为 \(p\)，旧颜色数至多为 \(c\)，\(\rho>0\)，\(D>0\)，而 `order : ℕ → ℕ` 可以任意非单调。构造使用共同块大小

\[
h=D\left\lfloor\frac{n}{KD}\right\rfloor.
\]

同一组实际 child classes 同时满足：每个父类至少有一个 child；每父 child 数至多为 \(2K\)；总 child 数至多为预先选定的 \(T\)；所有 child 大小为正、都等于 \(h\)、都可被 \(D\) 整除；并且

\[
h\ge \mathrm{order}(\#\mathrm{children}).
\]

最后一个性质在证明内部通过有限最大值 \(\max_{0\le t\le T}\mathrm{order}(t)\) 实现。没有使用 `order` 的单调性。所有 child 的不交并实际嵌入旧顶点集，逐父和全体保留量加丢弃量严格等于旧体积，真实总丢弃量至多为 \(\rho|\Sigma_i V_i|\)。

## 3. 任意旧一元标签的零错误基例

`ParentBlocks.exists_uniform_exact_unary_refinement` 将上述构造应用于任意旧 rank-one hierarchy。旧的一元字母表只要求有界，不要求大小为一。

旧标签被吸收到实际单色 child classes 后，同一组 classes 对每个后选目标字母表 \(b\)（只要求 \(b_1=1\)）都支持实际一元层次 \(Q\) 及显式 decoder。此时更高秩的 \(b_j\) 可以任意给定；本定理只构造 rank one。

同一个 \(Q\) 有精确等分、误差零的 profile balance，以及所有测试数与误差函数下的一元正则性和近等分性。后两者在 rank one 没有高秩条件。旧一元标签满足逐点解码等式，全部 `changedLabels` 集合严格为空。旧 unary pullback 被精确细化。

空父索引集被包含；旧字母表可能为零时，不会凭空选择 `Fin 0` 元素。正尺寸且非空的旧父类若没有任何 unary label，则相应旧 hierarchy 本来就不存在。

## 4. 非单射父类映射的实际层次

`Labeling.parentPullback P τ ι d` 定义整个 child 索引集上的同一个实际层次。父映射 \(\tau:J\to I\) 无须全局单射。

在 \(\tau\) 对面 \(X\) 单射时，实际赋值嵌入把 child 顶点送入对应的旧父类，并读取旧标签。该嵌入与所有子面限制交换。在有父类碰撞的 selected faces 上，使用显式默认 profile \(d\) 的常量标签。relation、lower boundary 的 membership、preimage、image 和计数身份均在 crossing faces 上证明。

一般 child profile 未必是某个旧 profile 的全局提升。`profileOnParent τ X hX p p₀` 因此只在当前 crossing face 上，将任意 child profile 的全部子面标签送到一个真实旧 profile；旧默认值 \(p_0\) 只用于该面之外。最终正则性传递对任意 child profile 成立。

一般拉回接口明确接收默认 profile；没有声称任意旧字母表在新增 child faces 上都存在默认标签。

## 5. 保留下闭面族的完整实际补全

`Labeling.AgreesOnFaces Q T K` 表示：\(K\) 中每个 selected face 的每个实际赋值上，两个标签完全相等。若 \(K\) 对取子面封闭，则其全部实际 relations 和 lower boundaries 也完全相同。

`RegularCellsOn T K q δ` 仅要求 \(K\) 中、秩至少为二的面，在各自非空实际 lower boundary 上具有目标密度 \(1/a_j\) 的正则性。模板 \(T\) 在 \(K\) 之外可以不正则。

单秩端点 `exists_selected_regular_rank_completion_bound` 从已经正则且平衡的前缀出发。指定面上保留原 top-label 函数；其他面上用实际正则等分构造。前缀逐点保留，整个新层次正则、近等分且平衡。精确商余大小只在新构造的面上断言；保留的标签不需要满足精确整数等分。

每一步通过前缀的真实 profile balance 取得非空局部 boundary 的正体积。新增秩只支付

\[
\sigma_r+\binom{|J|}{r+1}\delta_{r+1}
 |\operatorname{Profile}(J,r+1,a)|\le\sigma_{r+1}.
\]

`exists_selected_regular_hierarchy_completion_bound` 对秩归纳，真正构造整个层次。\(a_1=1\) 给出任意一元模板的精确 balance 零基例；下闭性确保后续补面不改变已保留面的低层边界。

进一步的 `exists_selected_hierarchy_completion_tolerances` 接受任意固定正目标误差 \(\eta_j\)、测试数 \(q>0\)、正字母表和 \(0<\sigma<1\)，先选择正内部误差 \(\delta_j\le\eta_j\) 和共同类阶阈值 \(N\)，再接受实际顶点类、\(K\) 和模板。它输出同一个 \(Q\)：

\[
\operatorname{RegularCells}(Q,q,\eta),\qquad
\operatorname{ApproxEquitableCells}(Q,\eta),\qquad
\operatorname{BalancedProfiles}(Q,\sigma),
\]

并且 \(Q\) 在整个 \(K\) 上逐点保留 \(T\)。输入模板必须在 \(K\) 上满足内部误差 \(\delta\) 的正则性。

## 6. 父类重复面的最终补全端点

`exists_parent_hierarchy_completion_bound` 已将实际父类拉回、正则切片与上述完整补全接到同一个结果。

固定 child 索引集 \(J\)、秩、字母表、测试数、目标误差和 balance 参数后，先选 \(\delta,N\)。这些参数先于实际旧索引集、父子顶点类、父映射、坐标嵌入、defaults、体积比例 \(\alpha\) 和旧层次 \(P\)。

输入条件是：旧层次在误差 \(\delta_j\alpha_j\) 处正则；\(0<\alpha_j\le1\)；每个非空的新 crossing boundary 至少占其对应旧实际 boundary 的 \(\alpha_j\) 比例。切片误差恰好为

\[
\frac{\delta_j\alpha_j}{\alpha_j}=\delta_j.
\]

所有 crossing faces 对取子面封闭，因此可以补全其余全部 faces。最终同一个 \(Q\) 具有全局目标正则性、近等分、profile balance、逐 crossing label 保留，以及对整个旧 pullback 的精确 refinement。碰撞面上的旧标签是常量，所以用新标签替换它们仍然是 refinement。由 \(\sigma<1\) 和 child classes 非空，所有完整 profile fibres 真实非空。

这个定理的 \(N\) 仍允许依赖预先给定的 \(J\)。旧正则性及实际 boundary-volume 条件是明确输入，不能从任意顶点切分自动推出。

## 7. 同一兼容 decoder 的实际逐面能量

一个 ambient compatible decoder 现在被证明控制每个 constituent 的实际局部 profile。局部错误事件的完整柱集包含于全局 profile 错误；精确乘积基数消去正的补空间体积。该步骤要求各顶点类非空，允许空指标面和空 profile cells。

令

\[
E(P,f)=\sum_{j<c}\sum_{e\in\operatorname{Face}_k(I)}
 E_{P|_e}(\mathbf1_{f_e=j}),\qquad F=|\operatorname{Face}_k(I)|.
\]

则 \(0\le E(P,f)\le cF\)，真实精确 refinement 对同一源使能量单调。兼容 face-decoding 误差预算为 \(\eta_Y\) 时，

\[
E(P,f)\le E(Q,g)
+2cF\sum_Y\eta_Y+4M(f,g),
\quad
M(f,g)=\sum_e\frac{|\{x:f_e(x)\ne g_e(x)\}|}{|X_e|}.
\]

解码项保留颜色和 constituent 数因子；来源编辑项不再乘颜色数。这里使用所有 ambient selected faces 的保守总和，没有声称仅收费当前 constituent 内的面。

## 8. 从单步构造实际获得有界停止三元组

`DecodedHostState` 包含自己的字母表、实际层次及逐面源颜色。字母表和源可以随步改变；整个过程的索引集、顶点类、秩、源面秩和颜色数保持固定。

真实步骤为 \(P\to R\to Q\)：\(R\) 精确细化 \(P\)，保留其旧源；\(Q\) 通过同一个兼容 decoder 近似 \(R\)，实际解码及改色费用合计至多为 \(\ell\)。检查的增量是

\[
E(R,P.\mathrm{source})-E(P,P.\mathrm{source})\le\varepsilon.
\]

若不停止，下一状态至少增加净能量 \(\varepsilon-\ell\)。在 \(\ell<\varepsilon\) 时，容量 \(cF\) 供应有限停止。

`exists_uniform_decoded_host_stabilization_bound` 先选择正界 \(T\)，然后接受实际顶点类、不变量 `Inv`、步骤规格 `Spec`、单步构造器和初始状态。单步构造器只需对输入规模 \(z\le T\) 成立。递推界使用 \(B_{m+1}=\max\{B_m,\mathrm{step}(B_m)\}\)，不假设 `step` 单调。

结论实际构造同一有界 \(P,R,Q\)，附带初态到 \(P\) 的有限可达性、`Inv P`、`Inv Q`、同一 `Spec`/`Step` 及旧源小增量。中间 \(R\) 不承诺满足 `Inv`。这里仍明确输入保持正则性、平衡、近等分、初始捕获等全部目标条件的单步构造器。

## 9. 剩余主线和下一步

实际单色 unary 基例、非单射 parent reindex、crossing-face regularity transport、碰撞面全秩补全，以及由有损单步构造产生停止点，均已落地。

还需将这些构造与同一个宿主产生的粗细 hierarchy 联合起来，实际供应一个满足全部 `Inv`/`Spec` 的有界多秩单步修复；证明低秩前缀准确解码同一被吸收 hierarchy，并使编辑预算先于任意最终误差函数选定。最终参数允许范围也必须由这个真实构造给出。

不能只增大新字母表来声称满足任意正函数约束，例如 \(2c/b\le\tau(b)\)。本阶段的固定字母表补全定理没有解除这一依赖循环。也不能由零解码错误或任意顶点切分自动推出细边界占旧边界的正比例。

此后仍需把实际宿主和最终 reduced 对象接到共享标签上，调用已证明的强计数及重复类型嵌入，闭合完整 uniform 密度等式。ordinary 主定理、直接余度分支及其既有结论保持完成状态；vertex–pair、simultaneous rational/cherry 和更强 polynomial inverse 分支仍单列。

## 10. 代码入口

以下名称均在 `SingletonTransfer.Regularity` 命名空间。

| 内容 | 主要声明 |
|---|---|
| 有界等大保色 child classes | `ParentBlocks.exists_uniform_parent_blocks` |
| 任意旧一元标签的精确基例 | `ParentBlocks.exists_uniform_exact_unary_refinement` |
| 非单射父映射的同一个实际层次 | `ComplexPartition.Labeling.parentPullback` |
| 任意 child profile 的局部旧 profile | `ComplexPartition.profileOnParent` |
| 实际 crossing 正则切片 | `ComplexPartition.RegularCells.parentPullback_on_crossing` |
| 保留指定面的一秩构造 | `ComplexPartition.exists_selected_regular_rank_completion_bound` |
| 下闭面族的完整实际补全 | `ComplexPartition.exists_selected_hierarchy_completion_tolerances` |
| 父类重复面的最终完整补全 | `ComplexPartition.exists_parent_hierarchy_completion_bound` |
| 同一 decoder 的实际逐面能量费用 | `ComplexPartition.hierarchyColourEnergy_decoded_source_edit_le` |
| 由有界真实步骤构造有限停止点 | `ComplexPartition.exists_uniform_decoded_host_stabilization_bound` |

逐模块声明、前提与范围另见 `theorem-map.json`。最终编译、陈述、公理和独立内核核验记录在本文件最后一节更新。

## 11. 本次最终核验记录

本阶段新增 **16 个数学模块、2,232 行 Lean 源码、80 个定理、17 个定义、1 个结构和 2 个 abbreviation**，共 100 项公开主声明。统一验证覆盖 **443 个模块、62,202 行源码、2,298 项主要声明公理审计和 2,306 项陈述查询**，编译零警告。成功统一构建从源码编译本轮全部新模块与总入口，复用 426 个源码及产物哈希匹配的基线数学模块；所有基线数学源码保持不变。全部主要声明及传递依赖通过独立空环境内核重放（79.172 秒）。公理依赖仅为允许的 Classical.choice、Quot.sound、propext；证明空缺、自定义公理、native_decide 和不安全证明声明均为零。独立只读语义审查覆盖了实际对象、量词顺序、边界情形、解码归一化、损失常数及未完成范围；本阶段未另增有限例检查。完整记录见 verification/phase30-audit-summary.json 和 verification/phase30-semantic-review.json。
