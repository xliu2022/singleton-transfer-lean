# 第二十九阶段：改变源颜色后的能量、最终配置与实际加层

## 1. 本阶段完成的接口

上一阶段已从任意实际初始 hierarchy 和颜色族构造同一对有界粗细分划及正则重着色。本阶段把它接到实际下一秩构造，并补上跨轮更改颜色和下层标签时需要的定量稳定性。新增结论全部使用实际赋值、实际编辑集合和实际胞密度。

现在已经证明：

- 改变源颜色后，单分划能量、粗细原始能量差和整个迭代能量账本具有显式编辑损失。
- 下层 hierarchy 仅能近似解码、不能精确 refinement 时，仍有带实际解码错误的单向能量控制。
- 弱正则性的异常质量在源编辑后可定量控制，不产生胞数损失；所有颜色合并的异常事件也只支付一次实际编辑集合。
- 同一个实际宿主近似可以同时满足预先指定的有限个最终配置，或整个有界最终参数向量盒。
- 这些最终配置可以决定下一层的完整字母表、各秩误差、测试数和 balance 预算；同一个宿主近似支持所有允许配置的实际加层。

完整加强正则性定理仍待联合构造所需的平衡、正则、可准确解码的低层前缀。这里的最终配置范围必须预先给定，实际加层端点仍明确接受该前缀及其解码错误界。没有把这两个存在性问题隐藏在参数选择中。

## 2. 源变化的能量损失

记 \(\mathcal E_P(f)\) 为同一实际分划 \(P\) 上，对每个面、每个颜色的条件均值平方能量之和，记

\[
M(f,g)=\sum_e\frac{|\{x:f_e(x)\ne g_e(x)\}|}{|X_e|}.
\]

`ChangedSourceEnergy.lean` 首先证明精确极化恒等式。对任意非负权重和取值在 \([0,1]\) 的函数，

\[
|\mathcal E_p(f)-\mathcal E_p(g)|
\le 2\,\mathbb E_\mu|f-g|.
\]

这里不要求权重总量为 1。指示函数版本将右侧写成实际对称差的质量；均匀权版本直接给出实际对称差比例，空空间也由总化除法一致处理。

一个编辑点恰好改变旧、新两个颜色指示函数。`ChangedSourceFamilyEnergy.lean` 因而得到

\[
|\mathcal E_P(f)-\mathcal E_P(g)|\le 4M(f,g),
\]

\[
\mathcal E_Q(g)-\mathcal E_P(g)
\le \mathcal E_Q(f)-\mathcal E_P(f)+8M(f,g).
\]

这两项不另乘颜色数或 profile 数。第二式本身不要求 \(Q\) 精确细化 \(P\)；需要能量差非负时，仍须另外使用 refinement 条件。

## 3. 跨轮改变源的实际能量账本

设第 \(t\) 轮在 \(P_t,P_{t+1}\) 上用旧源 \(f_t\) 测量能量增量，随后源变为 \(f_{t+1}\)。`ChangedSourceEnergyIteration.lean` 证明

\[
\sum_{t<n}\bigl(\mathcal E_{P_{t+1}}(f_t)-\mathcal E_{P_t}(f_t)\bigr)
\le \mathcal E_{P_n}(f_n)-\mathcal E_{P_0}(f_0)
+4\sum_{t<n}M(f_t,f_{t+1}).
\]

容量与停止判据的正式接口要求各顶点类非空；上面的原始 telescope 无此要求。因此，若颜色类型为 \(J\)、各顶点类非空，且

\[
|J|\,|\operatorname{Face}_k(I)|
+4\sum_{t<n}M(f_t,f_{t+1})<n\varepsilon,
\]

就存在某个 \(t<n\)，其旧源原始能量差不超过 \(\varepsilon\)。也可用预先给定的逐轮编辑预算替代实际测量值。

这是对给定实际序列的完整账本和停止判据。定理没有声称已经构造满足全部层次约束的序列，也没有把改变源前后的能量当作相同量。

## 4. 近似解码代替精确 refinement

对于实际旧标签 \(p\)、新标签 \(q\) 和真实 decoder \(D\)，`ApproximateRefinementEnergy.lean` 证明

\[
\mathcal E_p(F)\le\mathcal E_q(F)
+2\mu\{x:p(x)\ne D(q(x))\},\qquad 0\le F\le1.
\]

证明使用分划可测函数的能量变分下界：把旧条件均值通过 \(D\) 拉回新分划，只有实际解码错误点需要支付损失。没有假设旧、新胞体积接近，也不需要非空胞的体积下界。

`DecodedHierarchyEnergy.lean` 把这个界接到同一组兼容局部面 decoders 与已证明的 `decodeProfile`。该具体 hierarchy 接口要求各顶点类非空；旧、新 profile 胞仍可为空。若每个实际面标签的错误比例不超过 \(\eta_Y\)，完整实际赋值上的旧能量至多为新能量加 \(2\sum_Y\eta_Y\)。再更换源关系 \(E\to F\) 时，另加

\[
2\frac{|E\mathbin\triangle F|}{|X|}.
\]

对任意有限关系族求和时，解码项按关系数支付；颜色源的编辑项则利用旧、新两色恒等式，给出

\[
\sum_{j\in J}\mathcal E_P(1_{f=j})
\le\sum_{j\in J}\mathcal E_Q(1_{g=j})
+2|J|\sum_Y\eta_Y+4\frac{|\{f\ne g\}|}{|X|}.
\]

此处完整 hierarchy 的能量在其全部实际赋值空间上定义；每个面可以分别应用这个接口，但没有把不同空间的归一化混为一项。

## 5. 源编辑后的弱正则性

`WeakRegularityEdits.lean` 定义实际重编辑胞：胞内编辑点超过该胞的 \(\eta\) 比例。对 \(\eta>0\)，胞互不相交直接给出

\[
|\text{重编辑胞中的所有点}|\le\frac{|\text{实际编辑点}|}{\eta}.
\]

剩余胞中，如果旧误差为 \(\delta\)、新误差为 \(\varepsilon>0\)，且

\[
\delta\le\varepsilon,\qquad
\delta+\eta+\frac\eta\varepsilon\le\varepsilon,
\]

那么新源在同一胞上以它自己的新实际密度达到 \(\varepsilon\) 正则。于是新弱异常质量至多为旧弱异常质量加编辑比例除以 \(\eta\)。测试族和分划在这个步骤中保持固定。

所有颜色的异常集合并集也满足同一个界：各颜色共用一项重编辑胞事件。该编辑损失不会再乘颜色数。

取

\[
\eta=\frac{\varepsilon^2}{2(\varepsilon+1)},
\]

得到一个直接可调用的充分条件：旧弱异常质量在误差 \(\varepsilon/2\) 处不超过 \(\varepsilon/2\)，并且编辑比例不超过

\[
\frac{\varepsilon^3}{4(\varepsilon+1)},
\]

则新弱异常质量在误差 \(\varepsilon\) 处不超过 \(\varepsilon\)。不需要 \(\varepsilon\le1\)。

## 6. 已构造的同一宿主近似具有哪些新源保证

`JointHostApproximationStability.lean` 重新调用上一阶段的同一次实际构造，并对它输出的同一 \(P,Q,g\) 补充结论。设原编辑预算为逐面 \(\nu n^k\)，原能量阈值为

\[
\zeta=\left(\frac{\nu}{2(c+1)}\right)^2.
\]

新颜色族的原始 family gap 至多为

\[
\zeta+8\,|\operatorname{Face}_k(\operatorname{Fin}m)|\nu.
\]

对每个满足

\[
\delta(P.\mathrm{size})\le\varepsilon/2,
\qquad\nu\le\frac{\varepsilon^3}{4(\varepsilon+1)}
\]

的正 \(\varepsilon\)，同一细分划上的新颜色也有 \(\varepsilon\) 弱正则性。这里明确支付新源损失，未宣称新颜色继承旧阈值 \(\zeta\) 或旧误差 \(\delta\)。

## 7. 最终完整配置可以在宿主近似之后选择

`FinalConfigurationHostApproximation.lean` 接受任意有限配置集函数 \(\mathrm{allowed}(s)\)，其中 \(s\) 是实际粗分划尺寸向量。对每个允许配置 \(z\)，请求误差为 \(\gamma(s,z)>0\)，测试数为 \(r(s,t,z)\ge1\)。先逐个 \(s\) 取有限正误差下界，再对允许配置的测试数取上界，之后使用上一阶段的统一构造。

输出的同一组 \(P,Q,g\) 同时满足所有 \(z\in\mathrm{allowed}(P.\mathrm{size})\) 的请求。配置集可以为空；全参数向量版本允许任意有限坐标集 \(J\) 和

\[
z:J\to\mathbb N,\qquad z_i\le B(P.\mathrm{size}).
\]

最终 \(z\) 可以在 \(P,Q,g\) 之后选择。\(B\) 或 \(\mathrm{allowed}\) 必须预先给定，且此处只由粗尺寸向量决定。定理不供应尚未构造的多层 hierarchy 的最终参数界。

## 8. 同一宿主近似接入实际下一层

`AbsorbedColourRegularity.lean` 首先把任意颜色族在粗 polyads 上的正则性无损传到吸收 hierarchy 的实际 fibres 和 relations，包括空 profiles；不限定颜色必须来自某一种 repair 操作。

`JointScheduledRankExtension.lean` 允许下一层字母表 \(b(s)\)、全部秩误差 \(\delta(s)\)、测试数 \(q(s)\) 和 balance 参数都是实际粗向量 \(s\) 的任意预定函数。逐个 \(s\) 从已证明的 decoded rank extension 选择源及解码容差 \(\tau(s)>0\)，用它作为宿主粗正则误差。宿主复杂度界 \(T\) 得到以后，才在 \(s\le T\) 的有限盒上统一类大小阈值。

该端点构造同一组粗细分划 \(A,B\)、吸收 hierarchy \(C\) 和新源 \(g\)。\(C\) 精确细化初始 hierarchy，并保留严格低于当前被替换秩的原标签。随后，对任何以 \(b(A.\mathrm{size})\) 为字母表、已正则且平衡、并以足够小实际错误解码 \(C\) 的前缀 \(Q\)，构造同一 \(R\) 及 decoder，同时得到：

- \(R\) 的旧截断恰为 \(Q\)；
- \(R\) 的正则性、近等分性和指定的完整 profile balance；
- 新秩每个实际边界中的精确商余分块大小；
- 对 \(g\) 的局部及每个面整个赋值空间上的拆分错误界 \(2c/b_{r+1}\)；
- 对原始 \(f\) 的逐面实际解码错误界 \((\nu+2c/b_{r+1})n^{r+1}\)。

`FinalConfigurationRankExtension.lean` 又将这条构造与上一节的有限配置接口合并。下一层的整个字母表、全部误差、测试数和 balance 预算都可随 \((s,z)\) 变化。相同 \(A,B,C,g\) 支持每个允许 \(z\) 的上述 continuation；\(R\) 可以随所选配置及其前缀 \(Q\) 变化。

参数顺序为：预定数值函数及允许配置范围 → 逐配置正容差 → 共同宿主尺寸界 \(T\) → 有限最大值给出的 \(N\) → 全部实际顶点类、初始 hierarchy 和源颜色 → 同一 \(A,B,C,g\) → 允许配置和兼容前缀 \(Q\) → 实际下一层 \(R\)。没有在得到 \(T\) 之后重新选择前面的源容差。

## 9. 仍需闭合的主线

当前最主要缺口是实际前缀 \(Q\) 的存在性：它必须同时正则、近等分、平衡，保留要求的初始信息，并在同一组最终参数处准确解码宿主产生的层次。仅把未来字母表写成粗复杂度的函数，尚不能保证这个存在性。

逐次增大字母表的尝试还可能需要比较 \(2c/b\) 与任意正容差函数 \(\tau(b)\)。后者可下降得更快，因此不能未经证明就以“大到足够”为理由满足该预算。允许的有限最终配置范围也必须由真正的多层构造给出。

最低层还需处理实际顶点类精细化：吸收任意单点标签后，不能直接用要求 \(b_1=1\) 的平衡前缀代替。既有实际顶点细分、chunk 限制和父类碰撞界需要接到这一基例。

本阶段已经提供改变源的实际能量账本，以及近似解码的单步能量控制；下一步要用这些界构造满足上述约束的有界迭代，而不仅是向停止判据提供一个假定存在的序列。之后仍需完成 actual host 到最终 reduced 对象的共同组装，接回已有 strong counting 和 typed embedding，得到完整 uniform 密度等式。普通分支和直接 codegree 分支的既有完成结论未改变。

## 10. 核验说明

新源码已进入统一源码编译、逐项陈述查询、公理依赖审计与完整传递依赖的空内核重放，全部通过。具体通过数、源码行数、哈希和耗时见本阶段最终核验记录；单独模块编译之外，另外核验了整个共同导入入口及完整证明依赖。

## 11. 本次最终核验记录

本阶段新增 **11 个数学模块、1,677 行 Lean 源码、46 个定理和 3 个定义**。统一验证覆盖 **427 个模块、59,952 行源码、2,198 项主要声明公理审计和 2,206 项陈述查询**，编译零警告。最终成功构建从源码编译全部新模块与总入口，复用 415 个源码及产物哈希匹配的数学模块。全部主要声明及传递依赖通过独立空环境内核重放（75.323 秒）。公理依赖仅为允许的 Classical.choice、Quot.sound、propext；证明空缺、自定义公理、native_decide 和不安全证明声明均为零。本阶段未另增有限例检查。第一次总入口导入发现的局部实例重名已用唯一显式名称修正，之后重新编译了本轮全部模块；初次记录另存。完整最终核验记录见 verification/phase29-audit-summary.json。
