# 第四十五阶段：一般有理转移与五团樱桃密度

## 本轮结论

本轮闭合第四十四阶段明确列出的两条主要证明缺口：任意阶数有理转移的可执行目录／选择器／编译拼接，以及 K₅³ 樱桃密度上界。由后者得到数值序列与显式加权调色板推论。所有下述终点均已实际编译，并随统一入口通过空环境内核重放。

独立范围审查又补齐了两个此前只由分支覆盖的接口：任意三坐标测试系统的可执行总分派，以及樱桃转移中以真实边影子大小计算的精确阈值。

### 一般阶数的实际有限输出

`SingletonTransfer.rationalSingletonAlgorithm` 是普通 `def`。输入为 `k ≥ 3`、非空有限禁图族（每个成员有边）和满足原稿界的自然数 `q`；输出类型为 `Σ v : ℕ, KGraph k (Fin v)`。程序返回实际顶点数和有限边集，其有限测试可判定，终止证明已经给出。

令 `h` 为输入成员阶数的最大值，`T = 2^20 h²`，则界恰为 `Q = 8 T choose(T,k)`。没有加入旧版辅助界的额外最大值。

`rationalSingletonAlgorithm_spec` 证明同一个输出 `G` 有边、排除真实的 `q` 根分区，并且对每个满足 `|(⋃ S)| = k−1` 的测试系统都有 `π_S(G) = Ψ_q(π_S(F))`，同时满足标准最小余度密度的同一 Ψ 恒等式。最终调用者不需要提供辅助障碍图、目录实现、正则性或选择器预言机。

主要入口：

- `Theorems/GeneralEffectiveRationalSingleton.lean`
- `Theorems/GeneralEffectiveCatalogueProduct.lean`
- `Palette/GeneralFaceCatalogueComputation.lean`
- `Palette/GeneralFiniteRealization.lean`

### 表 1 的任意测试系统与精确影子阈值

`TestSystem.classifyThree` 是普通可执行定义。全部 256 个三坐标测试系统，经删除空坐标测试与非极大测试后，在坐标置换下恰归于九个代表；这九个代表对应表 1 的八行（空系统与一个单点测试同属普通密度行）。穷尽性由 Lean 内核归约验证。

`ThreeTestTransfer.algorithm S hl orders F hF hq` 对任意 `S : TestSystem 3` 返回实际的 `Σ n, KGraph 3 (Fin n)`。共同阈值 `threshold orders` 是四个已有可计算界的最大值，先于 `S` 选定。`algorithm_spec` 证明输出有边且其 `S` 密度恰为表 1 规定的 Φ、Ψ 或恒等变换。普通密度分支的乘积顶点型经实际可计算编码重标号；两个零密度分支实际输出三点单边图。

`ShadowCherryTransfer.computedGraph_spec` 进一步给出原稿精确的樱桃界 `q ≥ 2^100 h_*^8`，其中 `h_* = max_i |edgeShadow(F_i,2)|`，而非所有环境点对的数量。证明只缩小中间关联调色板的颜色空间，保留原图的全部顶点和所有排序。有限倍复制恢复完整调色板所需的单射分区障碍，并由已证的 blow-up 密度不变性保持精确公式。环境点对数仅影响输出大小，不再扩大 `q` 的阈值。

主要入口：`Density/ThreeTestClassification.lean`、`Theorems/ThreeTestSystemTransfer.lean`、`Theorems/EffectiveShadowCherryTransfer.lean`、`Palette/ShadowFaceFamily.lean` 和 `Constructions/SupportedJoinBlowup.lean`。

### K₅³ 的精确樱桃密度

`CherrySeed.cliqueFive_cherry_density_eq_one_third` 证明实际樱桃密度等于 `1/3`；对应有向关联关系的密度也等于 `1/3`。上界从完整的无色约化五团强制出现定理得到，下界由已证明的 F₃ 坐标和为一调色板给出。

本轮补齐 Berger–Piga–Reiher–Rödl–Schacht 五团证明所需的有限加权结构链：共同横截面、link holes、相交传递性、至多两个洞类别、双洞存在、洞的并、四／五指标混合邻域、锚点构造、洞增长、少坏樱桃双洞以及真正的双色化清理。

增长使用真实并集质量，每一步增加至少 `γ/2`。迭代次数取为严格大于 `2/γ`，因概率总质量至多一，增长分支终止在少坏樱桃分支。误差参数先于目标系统、字母表及概率律选定；增长引理没有错误加入 `error ≥ γ` 条件。

最终抽样包含每个点对上两种颜色质量均严格为正的条件。无色强制出现定理的调用者只需提供原系统的真实 completion density，不需提供洞、着色或分类结果。

原宿主上界使用 `CherryReducedApproximation` 先得到少例外补全线，再用固定长度的真实有限样本保留每条实际补全线。禁图自由性由逐点对投影保留。采样长度和例外容差先于原图及其正则性字母表选定。

主要入口：

- `Cherry/K5HoleGrowth.lean` 与 `Cherry/K5FewBadHoles.lean`
- `Cherry/K5HoleBicolourization.lean`
- `Cherry/K5GeneralForcing.lean` 与 `Cherry/K5GeneralReduced.lean`
- `Cherry/K5CompletionSample.lean`
- `Density/CherryCompletionCriterion.lean`
- `Theorems/CliqueFiveCherryDensity.lean`

### 数值序列与任意次序的显式调色板

`CherrySeed.sequenceGraph` 保持原来的可执行定义。现在 `sequenceGraph_exact_density` 证明对所有 `r : ℕ`，其实际樱桃密度恰为 `(2r+1)/(2r+3)`。`r = 1,2,3` 给出 `3/5,5/7,7/9`；密度序列严格增加并趋于一。零根边界 `r=0` 也被覆盖。

显式调色板有三个 F₃ 数据颜色和 `r` 个根颜色。数据颜色各有有理权重 `1/(2r+3)`，根颜色各有权重 `2/(2r+3)`。允许所有含根的非单色元组；全数据元组当且仅当坐标和为一。重复根但非全单色的元组正确保留。

`explicit_cherry_sequence_spec` 将实际输出图、精确密度、概率权重、有理权重的实数解释、所有补全线的下界及达到等号的输入、任意顶点次序下的不可着色性放在同一结论中。

主要入口：`Theorems/ExplicitCherrySequence.lean`、`Theorems/ExplicitCherrySequenceLower.lean`、`Cherry/ExplicitSeedPalette.lean`。

## 核验与恢复

统一验证覆盖 **1,545 个模块、167,402 行生产 Lean 源码、7,839 项公开主声明公理查询和 7,847 项陈述查询**，全部零警告。本轮相对第四十四阶段新增 98 个数学模块、12,296 行源码、556 项公开主声明。第四十四阶段的 1,446 个数学模块源码均保持不变。

从旧工作目录恢复的 52 个未归档模块全部收入本版，其中 50 个保持原样、2 个经修正后重新编译。每个新增／恢复模块的来源和 SHA-256 见 `verification/phase45-declarations.json`。

最终统一运行直接从源码重编 31 个模块，对 1514 个先前已验证模块核对工具链、依赖、源码与产物哈希后复用。较早的本轮统一运行记录保存在 `verification/phase45-intermediate-build.json`。全部公理查询及完整传递依赖随后通过独立空环境 Lean 内核重放，耗时 176.914 秒，导出 702,496,354 字节。

生产源码中 `sorry`、`admit`、`sorryAx`、自定义 `axiom`、`native_decide` 和 `unsafe` 均为零。公理依赖只包括 `propext`、`Classical.choice`、`Quot.sound`。

完整结果见 `verification/phase45-audit-summary.json`、`verification/build-results.json`、`verification/kernel-replay.json` 和逐模块编译日志。独立语义审阅另见本轮 general、mixed holes、cleaning/density 与 manuscript coverage 记录。

## 范围说明

本轮完成的是上述转移终点及 K₅³／樱桃序列缺口。`Theorems/Examples.lean` 中另一个 `F_{3,2}` 的数值余度示例仍显式以外部基准 `CodegreeDensity.density Direct.f32 = 1/3` 为前提；其直接构造、顶点／边数和一般密度变换已证明，但这里没有将那条独立外部基准冒充成无条件定理。

可执行表示与终止性不意味着这些巨大构造适合实际枚举。本轮执行了小规模目录、分区和有理调色板检查，没有展开天文规模的最终单禁图。
