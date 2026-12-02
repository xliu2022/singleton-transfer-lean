# 第三十三阶段：实际几何修复、固定宿主增量与累计保留量

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li、Xizhi Liu

## 1. 本阶段完成的实际构造

阶段 32 已构造任意三元颜色源的“实际三阶扩展或平均能量增量”二择，并把增量接到同一个原宿主的势函数。本阶段补上高增量分支中实际细分 A 到下一份二阶正则、等分、平衡层次 Q 的几何修复，并证明同一次修复的真实 decoder 错误、能量损失和数值 `FixedHostState.Step`。

最终入口为

```lean
ComplexPartition.exists_general_host_raw_triple_repair_before_errors
```

它允许任意有限有序父指标类型 I，给定 |I|=m、等大旧类及任意有界实际 raw face partition A，构造新的实际 child classes、父映射、联合顶点嵌入、Q、pair decoder 及总源 L′。同一个 Q 满足要求的正则性、精确等分、近等分、balance、全 profiles 非空及初始 unary 捕获；随后对任意原宿主嵌入、任意像外分区和任意未改动的三元源 H 给出统一能量界，并对任意满足 A.CapturesHierarchy oldP 的旧二阶层次给出对应的实际 Step。

本阶段尚未把所有这些构造接成统一截止下的完整有限几何迭代，因此无条件宿主兼容前缀仍记到二阶；没有将实际单步修复或条件停止定理写成无条件三阶存在性。一般多秩构造与完整 uniform 密度恒等式也仍未完成。

## 2. 把 A 的实际二元标签作为宿主源

对 A : FacePartition 3 I V，设每个真实 pair face D 的标签数 A.size D≤T，且 T>0。`RawPairHostSource` 将实际标签以 `Fin.castLE` 包含到 Fin T，定义总颜色源 L_A；在每个真实旧 crossing pair 上，它精确读取 A.label D，其他集合使用同一个默认值零。

这个编码保持原标签数值，且在每个 D 内反射标签相等。旧父面的身份保留在实际几何映射中，无须再把所有父面数乘入颜色数 T。

`RawPairHierarchyRepair` 将 L_A 作为阶段 32 宿主二阶构造的实际输入。因此，新 Q、子类和解码器是真正构造出来的。若旧顶点总数为 R_old=mn，用 ξ 表示该构造的 pair 修复预算（代码参数名为 ν），则

\[
\frac{2\,|\{L_A\ne L'\}|}{R_{\rm old}^2}
\le \xi+\frac1m.
\]

返回的 L′ 在每个实际 child pair 上严格等于 decode₂(Q.topLabel)，在这些 pair 的像外保留 L_A。这里 L′ 是真正的全旧域函数，不是一个没有给出具体源的编辑数上界。

## 3. 任意有限指标与参数顺序

`OrdinalHostCoordinates` 仅把二阶宿主构造的输入表示成 Fin m 坐标。它保留原始 A 在原指标 I 上；构造出来的 child hierarchy Q 和 decoder 也不再重新编号。实际父映射是

\[
\tau(j)=e(\operatorname{parent}(j)),\qquad e:\mathrm{Fin}(m)\simeq I.
\]

实际顶点嵌入、总源以及源编辑集合通过相应 sigma 等价传回原域。全部编辑数严格相等。原初始一元标签在每个 child class 上的常值被实际构造，进而供应对任意 default profile 的完整 unary parentPullback 捕获。

`GeneralRawPairHierarchyRepair` 及最终 `GeneralHostRawTripleRepairConstruction` 保留量词顺序：

1. 固定 m、raw 标签数界 T、目标字母表下界 M₀、整除要求 D₀、旧一元字母表，以及丢弃和 pair 编辑预算。
2. 选择新的 pair 字母表 M，满足 M≥M₀、D₀∣M。
3. 随后输入任意正的最终正则误差函数 η、测试函数 q，以及取值在 (0,1) 的 balance 函数 σ。
4. 选择 child 类数界 U；随后给出任意 child 类大小整除要求 D>0，再选择旧类大小 cutoff N。
5. 最后才输入实际 n≥N、有限类型 I（|I|=m）、V、初始一元 P₀ 和实际 A。

返回的 child parent map 满射，联合顶点映射单射，各 child class 等大且大小为 D 的正倍数，类数≤U。由满射也立即有 child 类数≥m。保留量与 exceptional 集满足精确计数恒等式及指定丢弃预算。

原宿主 Host、嵌入 oldι、像外分区 outside、三元颜色数 c 及源 H 都在这一次 Q 的存在量词之后。能量结论对这同一组已构造的对象成立。

## 4. 真正构造三元 profile decoder

`LocalPairProfileRead` 从 Q 的实际局部 rank-two profile 读取任意包含的 pair 标签，并证明其逐点等于 Q.topLabel 的实际限制。

`ParentPairSubfaces` 对 parent-crossing child triple e 中的每个父子面 D，构造唯一实际 child preimage。其无序顶点集合在任意 outer host embedding 下，与同一 parent assignment 的相应限制严格相等。父映射不需要全局单射，也不需要保持父子指标的线性顺序。

`ParentRawTripleDecoder` 沿原父 triple 的三个有序删除面对这些标签解码。合法的旧标签值恢复为原 Fin(A.size D) 元素；越界值有显式合法默认值零。因此得到一个全定义 decoder。父碰撞的 triple 使用 raw(∅) 作为默认值，不增加非空标签假设。

记原宿主上的实际 raw 分区为

\[
r=\operatorname{patchFaces}(\text{oldι},\text{outside},A),
\]

新分区为

\[
q=\operatorname{patchHierarchy}(\text{newι},r,Q),
\qquad
\text{newι}=\text{oldι}\circ\text{childEmbedding}.
\]

新域外保留的是整个实际 r。`ParentRawTripleHostErrors` 证明，所构造的共同 decoder D 满足真实集合包含

\[
\{r\ne D\circ q\}
\subseteq
\operatorname{cofaces}\bigl(\{L\ne L_{\rm new}\}_{\rm pairs}\bigr)
\cup C_{\rm parent}.
\]

L 与 L_new 是 L_A、L′ 通过同一个 oldι 延伸到原宿主、并使用同一个像外零色的源；C_parent 是实际 parent-collision graph 的注入像。证明直接检查同一三元 assignment 的三个 pair，未把错误集合包含或能量比较作为假设。

另一个独立实际构造 `HostFaceProfileEdits` 在真实 k-set 上记录全部删除面标签，证明其解码错误集合恰等于下层错误的 coface closure。这个有序删除面版本需要原顶点类型上的线性顺序；主线的几何 decoder 不需要给原 Host 排序。

## 5. 原宿主上的精确归一化

整个能量比较仍使用固定原宿主顶点数 N 和权重

\[
\mu_k(E)=\mathbf1_{|E|=k}\frac{k!}{N^k}.
\]

`HostSourceTransport` 证明，两份实际源通过同一个注入和相同像外颜色延伸时，真实编辑集合恰为旧编辑集合的像，编辑数严格相等；由于旧域嵌入原宿主，以 N 为分母的归一化编辑数只会减小。

`HostParentCollisionMass` 对实际父碰撞图的注入像证明

\[
\mu_k(C_{\rm parent})
\le \binom{k}{2}\frac nN
\le \frac{\binom{k}{2}}m.
\]

这里 n 是旧类大小、mn≤N。它不假设父映射全局单射，也没有 child 类数的乘法损失。三阶给出真实碰撞质量≤3/m。

实际 pair 错误的 coface 质量至多为 pair 归一化质量的三倍。因此同一个真实 decoder 的错误质量为

\[
\mu_3\{r\ne D\circ q\}
\le 3\left(\xi+\frac1m\right)+\frac3m
=3\xi+\frac6m.
\]

`HostRawTripleRepair` 在内部把真实源、decoder、coface 及碰撞预算全部接在一起。对任何固定的原始三元源 H : Finset Host→Fin c，得到

\[
\boxed{\mathcal E(r,H)
\le \mathcal E(q,H)+6c\xi+\frac{12c}{m}.}
\]

c 是原始三元源的颜色数；raw pair 字母表 T、新 pair 字母表 M、child 类数均不进入这个损失系数。源 H 在比较中保持完全相同。

## 6. 实际 Step 与严格增量保存

`HostPatchRefinement` 证明，A 捕获旧 pair hierarchy P 时，同一 oldι 和 outside 下的实际 hierarchy patch 精确地 factors through 实际 raw patch。`FiniteHostState` 将整个有限标签类型等价编码到 Fin(card alphabet)，保留源和能量；真实 raw refinement 和真实 decoder 错误由此供应 `FixedHostState.Step`。

最终构造端点不仅返回正则 Q，还对任意被 A 捕获的旧 P 返回这一实际数值 Step。三个 state 的 source 都是同一个 H。Step 的损失是

\[
\ell=6c\xi+12c/m.
\]

这里 Q 对初始 unary 标签的捕获是精确的；对旧 raw triple-profile 的恢复由实际近似 decoder 及其错误质量控制。新 Q 没有被宣称精确细化旧的二阶层次。

模块 `HostRawTripleRepairStep` 中的 `FacePartition.strict_host_gain_after_raw_triple_repair` 把阶段 32 的实际 raw triple 增量与此修复拼接。令

\[
G=\delta^2\frac29(1-\rho_{\rm total})^3.
\]

在 m≥3、旧类大小 n>0、原宿主大小 N>0 及 ρ_total≤1 的条件下，若旧实际保留量达到 (1−ρ_total)N，raw family gap>δ²|Face(3,I)|，且修复预算满足 ℓ≤G/2，则

\[
\boxed{\mathcal E(P,H)+G/2<\mathcal E(Q_{\rm patched},H).}
\]

这里两端都是同一原宿主上的实际 patch，且源 H 未改。使用 G 作为统一正增量时，仍须供应 G>0，例如 δ≠0、ρ_total<1。

当 G>0 时，`exists_uniform_pair_repair_loss_budget` 已形式化构造可支付的 ξ 和最小旧类数 m₀。可取

\[
\xi=\frac{G}{24(c+1)},
\qquad
m_0>\frac{48(c+1)}G.
\]

对全部 m≥m₀，两项费用各至多 G/4。这个预算在后续 raw 字母表 T、测试数及正则误差要求之前确定。

## 7. 真实嵌入链的累计保留量

对实际嵌套注入 C↪B↪A，`NestedHostRetention` 证明丢弃集合的精确不交分解

\[
D_{C\hookrightarrow A}
=D_{B\hookrightarrow A}\;\dot\cup\;
\iota(D_{C\hookrightarrow B}).
\]

因此实际丢弃数精确相加。每步相对于各自当前域的预算 ρ、σ 给出相对于原 A 的累计预算≤ρ+σ；原宿主 k-图因这些真实丢弃顶点而失去的归一化边质量≤k(ρ+σ)。

`HostRetentionChain` 进一步允许顶点类型逐轮改变，输入真实注入

```lean
step : ∀ i, X (i + 1) ↪ X i
```

并递归构造每个 X_n 到 X_0 的实际复合嵌入，证明

\[
|D_n|=\sum_{i<n}|D_{\mathrm{step}(i)}|.
\]

若每步真实丢弃数≤ε_i|X_i|，ε_i≥0，则

\[
|D_n|\le\left(\sum_{i<n}\varepsilon_i\right)|X_0|,
\qquad
|X_n|\ge\left(1-\sum_{i<n}\varepsilon_i\right)|X_0|.
\]

原宿主非空且累计预算<1 时，实际保留域非空；任意原宿主 k-图的真实失边质量≤kΣ_{i<n}ε_i，分母始终为 |X_0|^k。

这些定理构造实际复合嵌入并完成累计账本。每步的几何注入及对应预算仍是输入，没有将尚未构造的迭代序列隐去。

## 8. 仍须闭合的内容

本阶段已补齐实际高增量细分的几何修复与真实 Step。下一步需要在一个几何状态中统一编码当前类数、pair 字母表、保留嵌入、outside 分区、初始捕获及将来的类大小阈值；利用已经证明的构造，把有限盒的 cutoffs、整除安排与每轮丢弃预算组成真正的有界迭代，再调用停止定理排除持续高增量。

当前 uniform repair 在实际输入之前给出数值界，但完整迭代仍须证明每一步输出的类大小足以供给下一步、每个状态满足全部表示及正则不变量，以及累计保留量给出同一个正增量 G。精确数值状态 Step 不自动完成这些几何和调度义务。

还须将三阶步骤扩展为所需各秩的兼容构造，并闭合最终完整字母表向量的误差安排；随后将原宿主 top-irregular mass、最终 reduced extraction 与已证明的 strong counting、repeated-type embedding 组装起来。完整 uniform 密度恒等式尚未完成。此前 ordinary Theorem 1.1 和直接余度数 Theorem 4.25 的完成状态保持不变。

## 9. 本阶段最终验证

本阶段新增 **21 个数学模块、2,556 行 Lean 源码、81 个定理和 16 个定义**，共 97 项公开主声明。统一验证覆盖 **520 个模块、71,619 行源码、2,635 项主要声明公理审计和 2,643 项陈述查询**，编译零警告。统一构建从源码编译全部新模块与总入口（22 个模块），复用 498 个源码与产物哈希匹配的基线数学模块；基线数学源码全部不变。全部主要声明及完整传递依赖通过独立空环境内核重放（76.673 秒）。允许公理仅为 Classical.choice、Quot.sound、propext；证明空缺、自定义公理、native_decide 和不安全声明均为零。新模块使用固定 Lean 4.35.0-rc2、固定 mathlib、默认 heartbeats 和 -j1。本轮未另增有限例检查。完整验证及语义审查见 verification/phase33-audit-summary.json 与 verification/phase33-semantic-review.json。
