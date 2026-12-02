# 第三十四阶段：实际有限几何迭代与三元源正则近似

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li、Xizhi Liu

## 1. 本阶段完成的主线

阶段 33 已给出实际高增量细分的几何修复，但完整迭代所需的类大小阈值、实际状态表示、累计保留量和停止构造仍须接合。本阶段完成固定参数下的三元源几何迭代，并实际构造其初始状态和成功输出。

主入口是：

```lean
PairHostGeometry.exists_host_rankThree_source_stabilization
PairHostGeometry.exists_host_rankThree_source_approximation
PairHostGeometry.exists_host_rankThree_regular_approximation
```

输入是足够多、足够大的等大旧顶点类、任意初始一元标签及任意原三元颜色源。最终返回一个实际正则、等分、平衡的二阶 hierarchy，以及同一几何上正则的实际三元源。完整证明实际选择每轮的 raw refinement、child geometry、嵌入及分区；通过固定原宿主能量的容量上界排除持续高增量。

输出的三元源修改量按原宿主归一化只支付一次。循环中的原三元源 H 始终保持相同；只有成功停止后才构造 H′。

本阶段完成的是固定 q、γ、ν、ρ 和预先给定正函数 η(M,t) 下的三元源近似。最终三阶层次的指定字母表、精确等分与 balance，以及一般多秩的完整参数向量安排，仍是后续工作。

## 2. 最终定理的参数顺序与实际输出

固定颜色数 c>0、测试数 q>0、初始一元字母表函数 a、正函数 η(M,t)，以及正数：

- γ：成功三元源在每个实际二阶边界上的正则误差；
- ν：原宿主上的总源编辑质量预算；
- ρ：原宿主上的总丢弃顶点比例预算。

最终定理的量词顺序为

\[
\exists m_0\ge3,\quad
\forall m\ge m_0,\quad
\exists U>0,\quad
\forall d>0,\quad
\exists N>0.
\]

之后才给出实际 n≥N、旧类 V:Fin(m)→Type（每类恰有 n 个顶点）、任意一元 P₀，以及任意 H:Finset(ΣV)→Fin(c)。原宿主在这个端点中就是实际 ΣV。

输出实际几何 S，记其新类数为 t，pair 字母表为 M，等大子类大小为 h。它满足：

\[
m\le t\le U,\qquad M\le U,\qquad h>0,\qquad d\mid h.
\]

S 还包括实际联合顶点嵌入、像外分区和 hierarchy Q。Q 满足 `RegularCells`（误差 η(M,t)、测试数 q）、`EquitableCells`、`ApproxEquitableCells`、`BalancedProfiles`（误差 1/2）、全部完整 profiles 非空及 pair label cells 非空。每个保留子类中的初始一元颜色保持常值。

真正丢弃的原顶点数至多 ρ|ΣV|。同一个实际 H′ 满足：

1. 在最终实际 crossing triple 像之外，H′=H。
2. 对 Q 的每个实际非空三元边界及每种颜色，H′ 在其自身实际密度处满足 γ 正则性，测试族为 `FaceTest q`。
3. 原宿主真实编辑质量满足

\[
\mu_3\{H\ne H'\}\le\nu,
\qquad
\mu_3(E)=\mathbf 1_{|E|=3}\frac6{|\Sigma V|^3}.
\]

所有数值界都先于实际 V、P₀、H。U 还先于最终子类大小的整除要求 d。

## 3. 将实际几何与原宿主分区放在同一状态中

`PairHostGeometry` 同时存储有限有序指标、实际顶点类、正等大类大小、正 pair 字母表、实际 hierarchy、嵌入原宿主的联合单射、有限像外标签类型及像外分区。

状态的原宿主分区是实际 hierarchy patch，其数值编码 `toState H` 保持同一个 H，且能量精确相等。每个状态的能量都位于 [0,c]，与当前类数和标签数无关。

修复后的状态实际设置

```lean
embedding := childEmbedding.trans old.embedding
outside := old.rawPartition A
```

其像外标签类型也是这份实际 raw patch 的标签类型。由 A 的真实标签数界 T，得到

\[
|\mathrm{Outside}_{\rm new}|
\le |\mathrm{Outside}_{\rm old}|+\binom m3T^3.
\]

因此前向有限配置盒记录三个实际整数：当前类数、pair 字母表大小、像外标签数。类大小由反向安排另行控制。

`SourceProgress` 的每条实际高分支转移还记录：同一个 raw refinement A、A 对旧 hierarchy 的捕获、实际 `FixedHostState.Step`、新的保留域到旧域的真实嵌入 κ、κ 的真实局部丢弃量，以及严格能量增长。

## 4. 统一正增量和任意总丢弃预算

令

\[
\delta=\frac{\nu}{c+1},\qquad
G=\frac{\delta^2}{36},\qquad
\Delta=\frac{\delta^2}{72}.
\]

当原宿主保留比例至少为 1/2 时，真实 high family gap 给出的 raw host 增量严格大于 G。阶段 33 的修复损失为 6cξ+12c/m。本阶段先选择 ξ>0 和最小类数 m₀≥3，使所有 m≥m₀ 都满足该损失≤Δ。

随后选择有限 L，使

\[
c<L\Delta.
\]

这些选择不含后续 raw 或 repaired pair 字母表。令

\[
\alpha=\min\left(\frac14,\frac\rho2\right)>0,
\]

再选择 ε>0、ε<1，使 Lε<α。初始状态实际丢弃量≤α，阶段 i 的不变量要求实际累计丢弃量≤α+iε。对 i≤L：

\[
\alpha+i\varepsilon<2\alpha\le\frac12,
\qquad
\alpha+i\varepsilon<2\alpha\le\rho.
\]

因此每次使用的严格增量都是同一个 Δ，同时满足任意指定的正总丢弃预算 ρ。各轮增量始终在同一 H、同一原宿主权重下比较。

## 5. 前向复杂度界与反向类大小阈值

`GeometricRepairSchedule` 对任意阶段相关、未假设单调的数值界，通过有限盒最大值定义前向复杂度界 Bᵢ。

关键是实际修复先给出下一轮复杂度界，再接受任意类大小整除要求。若后续 n 轮已算得所需类大小 R，则当前轮请求包含 R 的整除数 D。实际输出 h>0 且 D∣h，直接推出 h≥R；随后才对当前有限盒中的输入 cutoff 取最大值。

这个反向递归真实供应每一步的阶数要求。它既不假设现成的迭代序列，也不假设输入 cutoff 关于 D 单调。

最终要求的 d 必须在提前成功时也成立。`SourceIterationInv` 因此显式包含 d∣order；实际单步在调度要求 D 时请求 dD，同时保证最终 d 和未来 D 的整除性。

## 6. 实际单步如何实例化停止定理

`exists_source_step_bound` 对同一个状态 S 与原源 H 调用实际源二择，得到真实 A。

- 成功分支实际构造 g，它在 S 的每个非空三元边界上正则，并满足真实逐面编辑和≤ν·|Face(3,I)|·h³。
- 高分支把同一个 A 送入实际有界几何修复，得到 Q、真实嵌套嵌入、局部丢弃预算和固定原源 Step。父映射满射保持类数下界，真实子类包含保持原一元标签，累计丢弃预算通过真实嵌入合成相加。

`exists_source_stabilization_from_geometry` 在内部实例化所有这些构造及其不变量。若连续 L 次都走高分支，能量至少增加 LΔ>c，与所有实际状态能量≤c 矛盾。因此构造出 i<L 的实际可达成功状态。

可达关系逐轮记录实际阶段、不变量和 `SourceProgress`。几何单步构造已由本工程定理提供，没有作为最终接口的额外存在性条件。

## 7. 初始状态和全原宿主成功源也实际构造

`PairHostInitialGeometry` 对常值 Fin(1) pair source 调用已经证明的实际二阶构造。它直接从任意初始一元标签生成 Good geometry，使用 PUnit 像外分区，并证明真实丢弃量及根一元颜色的保留。

初始 M_init、U_init 先于整除数给出。先用其复杂度界计算停止核心的 N_core，再请求初始整除数

\[
D=d\max(1,N_{\rm core}).
\]

实际初始正类大小被 D 整除，便同时满足核心 cutoff 和最终 d 的整除要求。

成功后的全原宿主源 H′ 通过真实三元 assignment 嵌入延伸，像外保持原 H。真实源编辑集合恰是局部编辑集合的嵌入像。所有 assignment 的原宿主质量之和≤1，因此

\[
\sum_e|\{f_e\ne g_e\}|\le\nu |\mathrm{Face}(3,I)|h^3
\quad\Longrightarrow\quad
\mu_3\{H\ne H'\}\le\nu.
\]

这个 ν 不乘迭代长度。高分支从未修改 H，各轮只修复用于势函数的 partition labels。

## 8. 实际未覆盖域与总误差事件

`crossingImage S k` 是所有真实嵌入的 k 元 crossing assignments 的像。`omittedCrossing S k` 直接定义为没有这种表示的原宿主集合。

对任意 k，已证明实际像的精确计数与原宿主质量：

\[
|\mathrm{crossingImage}|=\binom tk h^k,
\qquad
\mu_k(\mathrm{crossingImage})=k!\binom tk\left(\frac h{N_{\rm host}}\right)^k.
\]

在秩三，真实丢弃预算给出

\[
\mu_3(\mathrm{omittedCrossing})\le3\rho+\frac3t.
\]

最终 t≥m，因此最终同一 S、H′ 还满足

\[
\mu_3(\mathrm{omittedCrossing})\le3\rho+\frac3m,
\]

\[
\mu_3\bigl(\mathrm{omittedCrossing}\cup\{H\ne H'\}\bigr)
\le\nu+3\rho+\frac3m.
\]

遗漏事件包括真实丢弃顶点和未跨不同保留类的三元组；证明使用真实像的精确质量，没有把异常集合包含关系作为输入。非三元集合的权重为零。

## 9. 完成范围与下一步

现在已完成固定参数的实际三元源近似：初始几何构造、真实低/高分支、前向复杂度界、反向大小阈值、实际可达有限迭代、保留量、停止、终端全原宿主源及真实覆盖费用都已接通。

仍须完成：

1. 把成功的三元源与最终要求的三阶字母表、等分和 balance 参数同时安排，得到所需完整三阶 hierarchy。
2. 将真实几何状态和修复机制推广到一般所需秩，闭合最终完整字母表向量的误差及测试函数安排。
3. 将原始宿主的顶层异常质量、最终 reduced 对象、strong counting 与 repeated-type embedding 组装成完整 uniform 上界及密度恒等式。

现有结果的参数是在开始时固定的 q、γ、ν、ρ 与 η(M,t)。完整最终配置向量所决定的各秩误差不是本阶段定理的结论。当前源码因此继续把宽泛的多秩完成标记保持为未完成，并单独记录本轮已完成的实际三元源迭代。

## 10. 本阶段最终验证

本阶段新增 **15 个数学模块、1,924 行数学源码、64 个定理、20 个定义和 1 个结构**。统一验证覆盖 **535 个模块、73,560 行生产 Lean 源码、2,720 项主要声明和 2,728 项陈述查询**，全部零警告。

本轮从源码编译全部新模块与总入口，共 16 个模块；其余 519 个数学模块的源码和产物均通过哈希复核，旧数学源码全部未改动。全部主要声明及其传递依赖通过独立空环境内核重放，耗时 125.239 秒，导出闭包为 494,426,870 字节。公理依赖仅为允许的 `Classical.choice`、`Quot.sound` 和 `propext`；源码中的 `sorry`、`admit`、`sorryAx`、自定义 `axiom`、`native_decide`、`unsafe` 计数均为零。固定 Lean 4.35.0-rc2、固定依赖、默认心跳与 `-j1` 均保留。

核验记录为 `verification/phase34-audit-summary.json`、`verification/phase34-semantic-review.json`、`verification/phase34-statement-audit.json` 和 `verification/source-compilation-phase34.json`。独立语义审查覆盖实际对象一致性、量词顺序、早停整除性、真正的有限构造、源不变性、原宿主归一化及遗漏域质量。
