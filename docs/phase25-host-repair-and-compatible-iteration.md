# 第二十五阶段：宿主颜色修复、兼容解码与可继续加层的体积控制

论文：**From forbidden families to single forbidden hypergraphs**  
作者：**Heng Li, Xizhi Liu**

本阶段连接第 24 阶段的颜色近似与实际多层构造。新增七个数学模块：从任意宿主颜色产生正则源颜色；把源误差的选择提前到测试数和边界体积之前；构造共享子面兼容的实际解码；把逐边界误差转成全局误差；证明加入新秩后保留完整 profile 的体积界；最后将这些体积结论接回实际加层端点。

## 1. 任意宿主颜色的实际修复

固定秩 k≥2、有限指标集 I、初始字母表 a、源颜色数 c>0、正误差 δ，以及允许依赖实际输出 face-size vector 的测试数函数。先选统一复杂度界 t，再接受所有实际有限非空顶点类、初始 hierarchy P 和任意源颜色 f。

`exists_host_colour_repair_bound` 先应用已经证明的共同面正则化，再将异常 polyads 改为单色，得到真实的 face partition Q、吸收后的 hierarchy R 和修复颜色 g。每个源颜色在每个 R 的实际边界上按其实际密度达到 δ-正则。证明包含以下连接：

- Q 捕获初始 P；R 细化 P，严格低于被替换秩的标签值不变。
- 每个实际 R-profile fiber 与相应 Q-polyad 是同一个有限集合。
- 源颜色的全局 cell 正则性被转换为该实际边界内的过滤 cell 正则性，符合颜色近似的输入形式。
- 每个 k-面的实际改色数至多 cδ 倍该面的全部赋值数。

`exists_host_colour_repair_with_total_budget` 允许独立指定正则误差 ε>0 和总改色预算 ν>0，并证明

\[
\sum_{e\in\binom Ik}
\frac{|\{x:g_e(x)\ne f_e(x)\}|}{|V_e|}\le\nu.
\]

原始 f 没有正则性前提。输出 R 的低层正则性、近等分和 balance 还需后续构造；本结果没有直接给出这些性质。

## 2. 源误差先于测试数和边界体积

`exists_source_error_before_test_and_boundary` 使用明确的源误差

\[
\delta_{\mathrm{src}}
=\frac{\gamma^2}{2\bigl(c(M+2)+1\bigr)}.
\]

其量词顺序为

\[
(c,M,\gamma>0)
\Longrightarrow\delta_{\mathrm{src}}>0
\Longrightarrow(k,s,I,\rho>0)
\Longrightarrow N_0
\Longrightarrow\text{全部实际边界和源颜色}.
\]

因此源误差不依赖测试数 s、实际边界体积下界 ρ、秩或有限指标集。可以先用这个误差取得宿主正则化的复杂度界，再选择适合该复杂度的边界体积下界。

`exists_colour_count_and_source_error_before_tests` 还先按允许解码损失、颜色数下界和指定整除条件选择 M，然后才接受 γ。另两个端点允许输出测试数、体积下界和目标误差在实际选中的 M 处求值。

`exists_box_uniform_colour_approximation` 对预先给定的有限复杂度盒，统一选择源测试数、正源误差和规模阈值；允许参数函数不单调。盒界必须先给定，这不等于证明整个宿主构造存在一个自洽的最终复杂度界。

## 3. 真实解码误差的累计

设 b:X→B 是实际低层 profile，f 是旧标签，g 是新标签，decoder d 可以依赖 b。证明了精确计数恒等式

\[
\sum_{p\in B}|\{x:b(x)=p,\ f(x)\ne d(p,g(x))\}|
=|\{x:f(x)\ne d(b(x),g(x))\}|.
\]

因此每个边界内的错误比例至多 ν，就得到整个面的错误比例至多 ν，不出现额外的 profile 数因子。空边界自动贡献零。

两轮近似的解码错误分别至多 ν、μ，低层 profile 的真实变化比例至多 κ，则组合错误至多

\[
\nu+\mu+\kappa.
\]

这是三个实际错误集合的并集界，适用于指定的实际 ambient。新旧 profile 可以属于不同类型，第二轮 decoder 可以读取完整的新 profile。

`decoded_rank_edit_bound` 已把逐实际边界的估计接回 rank approximation，输出整个面的实际解码误差。

## 4. 显式构造共享子面兼容的解码

给定新 hierarchy Q 和每个选定面 X 的局部 decoder D_X，定义

\[
\mathfrak D(p)(X)=D_X(p|_X),
\qquad
(Q.\operatorname{decode}D)_X(x)
=D_X\bigl(\operatorname{profile}_{Q|_X}(x)\bigr).
\]

这里每个 D_X 可以读取 X 的全部局部新 profile，包括 own label 和低层标签。代码证明实际赋值的交换恒等式

\[
\operatorname{profile}_{Q.\operatorname{decode}D}(x)
=\mathfrak D\bigl(\operatorname{profile}_Q(x)\bigr).
\]

若两个新 profile 在一个共享面上一致，解码后在该面及全部选定子面上也一致。实际新 fiber、relation 和 lower boundary 分别包含于同一个解码 profile 的对应集合。因此这里构造了统一的全局 profile map，未另设其存在性或共享子面兼容性假设。

若旧 hierarchy P 与解码新 hierarchy 在各面 Y 上的实际标签错误比例至多 η_Y，得到

\[
|\{x:\operatorname{profile}_P(x)
\ne\mathfrak D(\operatorname{profile}_Q(x))\}|
\le\Bigl(\sum_Y\eta_Y\Bigr)\Bigl|\prod_iV_i\Bigr|.
\]

这个结果直接供应上一节复合误差中的 κ，最终预算为 ν+μ+Σ_Yη_Y。构造不需要所有抽象 profile 都有实际实现。

## 5. 加层后保留 profile 体积，只支付新层误差

设 Q 的最大秩为 r+1，P=Q.truncate，新增秩有

\[
C=\binom{|I|}{r+1}
\]

个面，新字母表大小为 M=a(r+1)，全部实际赋值数为 N。只对新秩约束逐次进行差异计数，旧低层完整 domain 作为固定背景，得到

\[
\left||F_Q(p)|-M^{-C}|F_P(p_{\le r})|\right|
\le C\gamma N.
\]

证明每一步都调用实际单面差异计数，再做有限望远镜。旧低层正则误差没有重新进入这个估计。

完整 profile 数满足精确递推

\[
L_{\mathrm{new}}=L_{\mathrm{old}}M^C.
\]

因此若 P 的 profile 体积误差为 σ，只需

\[
\sigma+C\gamma L_{\mathrm{new}}\le\sigma'
\]

就能推出 Q 的 profile 体积误差为 σ'。`exists_rank_balance_tolerance` 证明：新字母表已定后，对任意正 balance 余量和任何正误差上限，都可选到满足这个预算的正 γ。

## 6. 已组装的实际加层端点

`exists_balanced_rank_colour_approximation_bound` 现在接受同一个实际低层 P 的正则性和已有 `BalancedProfiles P σ`，以及源颜色在该 P 的真实边界上的正则性。它不要求旧层具有精确商余等分，也不要求旧层当前正则误差重新满足完整计数预算。

在明确的新秩 balance 预算下，实际构造的 Q 同时满足：

1. 截断 Q 恰好得到 P，旧低层标签不变。
2. 全部层满足指定的 `RegularCells`。
3. 全部层满足 `ApproxEquitableCells`，新层另有精确商余大小。
4. Q 保留指定的 `BalancedProfiles Q σ'`；取 σ'<1 时，可作为下一秩的体积输入。
5. 逐实际边界和整个实际面的解码错误，均至多 2c/a(r+1) 倍相应赋值数。

若 σ'<1，已有的非空性引理还给出所有完整 profile 非空。源颜色正则性始终在同一个 P 的实际边界上陈述，没有在不同构造对象之间替换边界。

## 7. 仍须完成的共同构造

目前尚未得到完整的宿主适配多层正则化循环。需要把以下性质安排在同一个输出上：

- HostColourRepair 给出的源颜色正则性；
- 低层的正则性、近等分及 profile balance；
- 低层近似之后，源颜色正则性在最终真实边界上的传递；
- 有界循环、兼容解码、全部累计改动，以及在整个最终复杂度向量处求值的误差函数。

本阶段解决了加层后 balance 的保留，以及实际兼容 profile map 的构造。一般的低层修复与源正则性仍需联合安排。随后才能组装最终 reduced 对象并闭合完整 uniform 密度等式。ordinary 分支、直接余度定理及有理变换的已完成范围不变；vertex–pair、cherry 等分支仍待后续证明。

## 8. 源码与核验

| 模块 | 主要内容 |
|---|---|
| `HostColourRepair.lean` | 任意宿主源颜色的真实修复及总改色预算 |
| `ScheduledColourApproximation.lean` | 源误差提前选择、实际输出参数处的局部近似、有限盒统一 |
| `DecodedLabelEdits.lean` | 分纤维精确计数与两轮误差累计 |
| `HierarchyDecoding.lean` | 实际兼容 profile decoder 与共享子面一致性 |
| `RankDecodedApproximation.lean` | 逐边界解码到整个实际面的连接 |
| `RankProfileBalance.lean` | 仅支付新秩误差的实际计数及 balance 传递 |
| `BalancedRankApproximation.lean` | 保留完整体积控制的实际加层端点 |

模块位于 `SingletonTransfer/Regularity/`。具体声明清单、统一编译、公理审计、声明检查及独立内核重放记录见 `verification/phase25-declarations.json`、`verification/phase25-audit-summary.json`、`verification/final-summary.json` 和 `verification/kernel-replay.json`。

针对性检查保留了一个必要的边界例子：两轮颜色解码各自完全准确，但只改变低层 profile 就可能使组合解码处处错误。因此累计预算中的 profile-change 项不能省略。这由 `verification/Phase25DecodingChecks.lean` 直接核验。
