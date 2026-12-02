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

## 以下为历史阶段记录

旧阶段的“尚未完成”描述仅代表当时版本；当前结论以本文件顶部和第四十五阶段证明图为准。

# 第四十四阶段：完整可执行顶点对转移与种子序列

## 已完成的数学结论

顶点对分支已得到完整的可执行有限构造。程序实际计算宿主层级及源稳定化的复杂度、三元删除模量、加权根修复界和有限调色板目录界，再计算输出超图。最终定理证明输出有边，密度等于输入密度的精确 Phi 变换，并满足原稿的完整根面二分结论。至此三个专门转移分支都有可执行的输出程序。

删除模量处理任意实数概率权重，给出实际删除后的对象。复杂度函数先于具体宿主选定；证明没有额外假设一个未构造的界，也没有用外部预言机代替有限搜索。

K5³ 的三色种子下界已完成。F3 调色板允许恰好坐标和为一的三元组；对十个三角形的坐标和做双重计数，证明 K5³ 无法在此调色板中着色，再得到樱桃密度至少为 1/3。

从这一种子出发，迭代有向树和物理点对面编译器已给出每个 r 对应的实际有限超图。程序和终止证明均已完成，其密度严格等于 Psi_r(K5³ 的实际密度)。这里尚未把种子密度替换成 1/3；这一步仍待上界证明。

一般阶数的原宿主余面密度、固定核心源稳定化、加权坏前缀采样及对所有有界宿主几何统一的计数系数也已补齐，正在接入最后的提取与编译结论。

## 核验

统一验证覆盖 **1447 个模块、155,006 行生产 Lean 源码、7,283 项主要声明和 7,291 项陈述查询**。新增 64 个数学模块、5,923 行源码、306 个公开声明（含 210 个定理）。40 个模块从源码重新编译，1407 个先前已验证的未变数学模块核对源码及产物哈希。全部零警告。独立空环境内核重放耗时 150.366 秒，导出依赖 667,026,537 字节。生产源码中的 sorry、admit、sorryAx、自定义 axiom、native_decide、unsafe 均为零；仅使用 Classical.choice、Quot.sound、propext。

## 尚未完成

一般阶数的最终目录、选择器与编译拼接；K5³ 密度不超过 1/3 的上界证明；据此得到的数值序列密度 (2r+1)/(2r+3) 和显式加权调色板推论。**此版本不是全文完成声明。** 冻结后的新证明将在后续版本核验。


## 历史阶段记录

当前完成范围以上文为准。

# 第四十三阶段：完整可执行转移与精确有理算法

## 已完成的数学结论

有向单关系构造现在是完整的可执行程序。固定核心采样界由有理数公式给出；程序枚举实际有限目录乘积，判定原始根与数据分拆条件，搜索第一个满足要求的对象。原有最终障碍定理证明搜索必定结束。输出保留全部颜色，密度恰为原有限族的 Psi 变换，并位于原始 BaseJoin 之外。

樱桃转移也已成为完整可执行构造。源图全部次序、所有点对面和孤立点经规范编码保留，再接入可执行的 Ramsey 面编译器。程序输出实际有限三图，并证明精确 Psi 密度以及强弱两种物理点对标签结论。

原稿针对任意弱物理根类障碍的下界已完成。证明把受边支撑的源面嵌入延伸到全部源面，处理非边面和孤立点，再用实际有限 join 模型及樱桃表示得到下界。基础章节的单顶点测试与普通密度等价、含全面测试的零密度情形也已补齐。

有理线性规划求解器通过 Fourier–Motzkin 消元判定可行性，已经证明与实数可行性等价，并能返回实际有理解。精确团边缘分布判定和一般阶数的有限调色板目录直接使用此求解器。标量稳定性也有了可执行的有理网格证书搜索，正确性和终止性均有证明。

一般阶数的实际固定核心通用乘积编译器、有限目录判定、加权面采样已完成。正则性与删除引理所需的有理参数、能量迭代预算也在逐层接合；完整宿主复杂度函数尚未包含在本版本中。

## 核验

统一验证覆盖 **1383 个模块、149,010 行生产 Lean 源码、6,977 项主要声明和 6,985 项陈述查询**。新增 104 个数学模块、8,429 行源码、539 个公开声明（含 324 个定理）。106 个模块从源码重新编译，1277 个未变基线数学模块核对源码及产物哈希。全部零警告。独立空环境内核重放耗时 151.969 秒，导出依赖 642,834,079 字节。生产源码中的 sorry、admit、sorryAx、自定义 axiom、native_decide、unsafe 均为零；仅使用 Classical.choice、Quot.sound、propext。

## 尚未完成

一般阶数的原宿主提取及最终目录、选择器、编译拼接；顶点—点对分支的完整可执行障碍界，尤其是删除引理所需的宿主层级与源稳定化复杂度函数；K5³ 密度为 1/3 的数值种子，以及据此得到的显式樱桃序列和调色板推论。**此版本不是全文完成声明。** 冻结后的新证明将在后续版本核验。


## 历史阶段记录

当前完成范围以上文为准。

# 第四十二阶段：有向单关系、樱桃表示与转移

## 已完成的数学结论

有向分支已完成实际有限单关系的存在定理：精确密度等于原始有限族的 Psi 变换，并且位于原始 BaseJoin 之外。参数界保持原稿规定。有向乘积目录的全局截断界仍需转成经过认证的可执行构造。

樱桃密度与有向面调色板密度的表示等式已完成，涵盖任意有限族及源顶点次序。原宿主提取、正计数、例外线补全及未补全部分的真实嵌入均有证明。最终樱桃转移得到实际有限三图、精确 Psi 密度、强弱两种物理点对标签结论，没有未证明的提取或计数前提。

有限 Ramsey 面编译器可执行，保留所有源面与孤立点，搜索谓词可判定且终止性已有证明。整条樱桃输入到输出算法还需要有向单关系构造的可执行截断。

基础部分已加入极大测试归约、非极大及空测试删除、坐标置换不变性，以及 q>2 时三阶变换的根式逆公式。CSP 采样截断和固定根预算已有显式有理数版本。

## 核验

统一验证覆盖 **1279 个模块、140,471 行生产 Lean 源码、6,438 项主要声明和 6,446 项陈述查询**。新增 76 个数学模块、5,748 行源码、293 个公开声明（含 193 个定理）。77 个模块从源码重新编译，1202 个未变基线数学模块核对源码及产物哈希。全部零警告。独立空环境内核重放耗时 208.937 秒，导出依赖 627,148,389 字节。生产源码中的 sorry、admit、sorryAx、自定义 axiom、native_decide、unsafe 均为零；仅使用 Classical.choice、Quot.sound、propext。

## 尚未完成

一般阶数的最终有理轮廓目录、提取、选择器和编译拼接，以及精确有理边缘分布的可执行认证；顶点—点对转移的可执行障碍界；有向与樱桃转移的完整可执行输出；原始弱物理根类下界、单顶点测试及含全面测试的零密度结论（尚未收入本冻结版本）；K5³ 密度为 1/3 的数值种子，以及由此得到的显式樱桃序列与调色板推论。**此版本不是全文完成声明。** 冻结后完成的证明将进入后续统一核验。


## 历史阶段记录

当前完成范围以上文为准。

# 第四十一阶段：顶点—点对转移、有向选择器与樱桃计数

## 已完成的数学结论

顶点—点对密度分支的主存在定理已完成：从原始有限三图族得到实际有限三图，边集非空，密度恰好等于原稿规定的 Phi 变换，并满足原稿的完整根与面分拆结论。参数界保持 q≥2^100 h^8。有限保度扩展、加权乘积选择器和最终目录组装已接合。当前仍须把统一障碍界的存在证明变成可执行且经过认证的截断界；给定该界后的有限构造可执行。

有向分支的实际乘积已经完成重截面、三个不同固定点、补全闭包和共同坐标集中。交叉估计保留原始有向位置，根标签选择和有限克隆选择将乘积分拆实际提升为某个核心因子的分拆。最终带辅助顶点的选择器直接使用原稿参数界，已消除中间分析和数值假设。有限目录的最终单关系密度等式仍在下一阶段继续。

一般秩分支已完成原始最小共度条件下的真实 KGraph 乘积闭包与根集中。带固定核心和面标签的最终选择器、编译接合及精确有理边缘分布的可执行认证仍在继续。

樱桃分支已完成在字母表大小之前选定正常数的观测计数定理、张量准则及真实约化模型嵌入。超过原始有向密度即可强制约化嵌入，结论不携带未证明的观测或计数前提。原宿主提取、反向比较及最终转移不包含在本冻结版本中。

## 核验

统一验证覆盖 **1203 个模块、134,645 行生产 Lean 源码、6,145 项主要声明和 6,153 项陈述查询**。新增 120 个数学模块、9,713 行源码、485 个公开声明（含 346 个定理）。121 个模块从源码重新编译，1082 个未变基线数学模块核对源码及产物哈希。全部零警告。独立空环境内核重放耗时 142.104 秒，导出依赖 616,960,549 字节。生产源码中的 sorry、admit、sorryAx、自定义 axiom、native_decide、unsafe 均为零；仅使用 Classical.choice、Quot.sound、propext。

## 尚未完成

一般有理分支的最终面乘积选择和编译接合、精确有理边缘分布的可执行认证；顶点—点对分支的可执行障碍截断界；樱桃分支的原宿主提取、反向比较、表示和最终转移；有向有限目录的单关系精确密度；余下测试系统归约、零密度结论和三阶根式逆公式。**此版本不是全文完成声明。** 冻结后新增的工作将在后续版本统一核验。


## 历史阶段记录

当前完成范围以上文为准。

# 第四十阶段：有向精确递归、全局标签延拓与固定位置乘积

## 本阶段完成

有向递归树的真实有限构造、超过目标密度时的单射嵌入、以及逼近目标密度的避开构造均已证明。因此单步及任意层迭代的精确有理密度公式成立；分区类容量也恰好等于该公式。输入可以有不同的源顶点数。标准化保留全部孤立顶点，实际的单射和反向同态连接原始输入与统一阶数输入；数值有限输入的标准化和递归本身可执行。

有向乘积分析已完成真实锚点链接的行、列度界及非对称平稳核。乘积交叉独立质量界、条件一阶能量下界、与因子数无关的重截面存在定理，以及两个大截面迫使第三截面很小的估计均已证明。集中到共同坐标和最终单因子选择仍在继续。

根标号已从修复后的核心延拓到全部原始颜色。修复、根固定与有限证据的合成给出统一的局部到整体度界；进一步得到真实的有界诱导障碍，它不能同态映入任何原始根类成员。界先于密度参数及宿主类型选定。当前紧致性证明给出自然数界的存在；可执行的数值界提取、顶点—点对选择器及最终转移仍在继续。

固定若干位置的乘积抽样已完成实际保留锚点通道、条件分布和联合矩估计，并据此选出真实锚点，使两个剩余条件截面同时足够大。有限类型目录的规则编译器已完成。几何补全及最终选择器与编译器的接合仍未完成。

cherry 分支已完成保留轮廓调色板的全部输入完成度，以及有序蓄水池和参考间隙分布的实际替换界，涵盖每个外部目标位置。完整观测、计数、宿主提取和表示结论仍在接合。

## 核验

统一验证覆盖 **1083 个模块、124,810 行生产 Lean 源码、5,660 项主要声明和 5,668 项陈述查询**。新增 92 个数学模块、7,594 行源码、536 个公开声明（含 367 个定理）。93 个模块从源码重新编译，990 个未变基线数学模块核对源码及产物哈希。全部零警告。独立空环境内核重放耗时 159.945 秒，导出依赖 596,378,570 字节。生产源码中的 sorry、admit、sorryAx、自定义 axiom、native_decide、unsafe 均为零；仅使用 Classical.choice、Quot.sound、propext。

## 尚未完成

一般有理变换的几何固定位置补全、最终选择与编译接合；顶点—点对分支的加权稠密影选择器、保度有限扩展、可执行截断界和完整转移；cherry 完整观测计数、原宿主到约化完成度提取、表示、有向乘积单图选择及最终转移；余下测试系统归约、零密度结论及三阶根式改写。**此版本不是全文完成声明。**

冻结后继续开发的文件不包含在此版本中，会在后续版本统一核验。


## 历史阶段记录

当前完成范围以上文为准。

# 第三十九阶段：有向密度基础、加权根修复与有限规则编译

## 本阶段完成

有向三元关系的有限极值极限、超饱和、完整放大不变性和同态单调性已全部证明。副本是实际保持位置的单射，源关系的孤立顶点保留。进一步证明：任意超过有向阈值的码度，都给出统一的正同态计数下界；常数先于调色板的颜色数和任意实数权重选定。全部输入（包括重复和零权重颜色）的完成质量都有对应。完整放大的加权 Jensen 幂次不等式也已完成。

完整的加权根标号修复已完成，产生真实的子调色板及真实的标号，而不是假设存在修复。有限根固定也已证明。实际根质量满足两条标量不等式；唯一最优点和紧致性给出密度参数变化之前统一选定的稳定性容差，并覆盖后续精确延拓所需的数值条件。精确延拓及完整顶点—对转移仍在接合。

固定若干位置后的单射抽样已完整处理：剩余单射有精确的均匀分布，任意保留的自由位置也有精确边际；固定位置为常量；剩余通道的中心化误差和边际分布变化均有明确上界。实际乘积独立集的重截面定理已证明，常数不依赖因子个数。

有限规则编译器已完成实际的有类型图样实现和高阶面标号拼接。带标签的线性约束提升可处理重复类型；不同图样的实际支撑至多相交一个顶点，因此大小至少二的面标号相容。最终单图定理仍需要后面的根部选择和编译接合。

cherry 分支新增了实际张量分块近似、码度保持、阈值化和线性计数界，以及观测律的有限 Ramsey 同质化、蓄水池块方差界、鲜抽样与复用抽样的 Jensen 比较。完整观测引理和有向关联表示仍在组装。

## 验证

统一验证覆盖 **991 个模块、117,122 行生产 Lean 源码、5,124 项主要声明和 5,132 项陈述查询**。本阶段新增 117 个数学模块、9,334 行源码、571 个公开声明（含 418 个定理）。118 个模块从源码重新编译，另有 873 个基线数学模块逐一核对源码与产物哈希。全部零警告。独立空环境内核重放耗时 138.621 秒，依赖导出 583,023,931 字节。sorry、admit、sorryAx、自定义 axiom、native_decide、unsafe 的生产源码检查均为零；只使用 Classical.choice、Quot.sound、propext。

## 剩余范围

继续完成一般有理变换的最终单图选择及编译接合；顶点—对分支的精确标号延拓和完整转移；cherry 完整观测与计数、表示、有向递归容量和乘积单图构造及转移；余下测试系统归约、零密度结论，以及三阶根式改写。**此版本不是全文完成声明。**

冻结后继续开发的证明不包含在本版本中，将在后续版本统一核验。


## 历史阶段记录

当前完成范围以上文为准。

# 第三十八阶段：一般码度对应、加权约束修复基础与顶点—对表征

## 本阶段完成

任意正均匀度、任意禁图族的全块测试密度，已与实际最小码度阈值证明相等。证明直接控制全部低码度前缀的比例，再用实际单射抽样得到指定大小的诱导子图。反向估计包含重复前缀的精确误差。对每个充分大的目标阶数都适用的抽样定理，也证明了有限极值密度序列收敛。

顶点—对密度的调色板表征已从原始宿主完整接通。一个针对全部低度标签并集的实际测试控制坏颜色比例，误差不乘颜色种类数。多组坏标签的共同删除、条件度保持、原始分区质量清理和缩减结构容量定理一起给出完整等式。

有界混合元数的可满足性测试已完成，零元约束也包含在内。所有元数共用同一个实际标号。将约束补成最大元数的单射约束后，损失至多为全元组发生碰撞的概率；完整计数关系已证明。空宿主、小宿主直接处理。进一步用真实均匀克隆和有限闭集论证，已推广到含零权重的任意实数概率权重。

真正的任意实数权重 partite 删除引理也已完成，删除阈值先于颜色数选定。证明把无权删除转回原有关系，使用实际克隆纤维与保留率阈值，不以加权删除为假设。

有理单图选择所需的分析部分新增了实际锚定交叉边、图乘积独立集质量上界，以及与乘积因子数无关的导数能量和高阶余项界。最终重截面选择、根部选择和单图编译仍在继续。

## 验证

统一验证覆盖 **874 个模块、107,669 行生产 Lean 源码、4,553 项主要声明和 4,561 项陈述查询**。本阶段新增 73 个数学模块、5,806 行源码、331 个公开声明（含 251 个定理）。74 个模块从源码重新编译，另有 800 个基线数学模块逐一核对源码与产物哈希。全部零警告。独立空环境内核重放耗时 124.053 秒，依赖导出 567,303,459 字节。sorry、admit、sorryAx、自定义 axiom、native_decide、unsafe 的生产源码检查均为零；只使用 Classical.choice、Quot.sound、propext。

## 剩余范围

尚需完成一般有理变换的最终单图选择与编译；顶点—对分支的根部固定、稳定性、精确标号延拓和完整转移；cherry 表征、有向单图构造和转移；余下测试系统归约、零密度结论，以及三阶根式改写。**此版本不是全文完成声明。**

此冻结版本不包含冻结后继续开发的源文件；那些证明将在后续版本统一核验。


## 历史阶段记录

当前完成范围以上文为准。

# 第三十七阶段：约束系统可测试性与同时有限族变换

## 本阶段完成

有限域约束系统的单侧可测试性已无条件完成：固定正整数 arity 和域大小后，对任意正误差，存在先于宿主选定的有限局部门槛。所有小实例可满足，便能构造全局标号，使实际违反约束的总数不超过误差乘以顶点数的 arity 次方。证明包含真正的线性提升、可满足性双向保持、独立不等分布计数、单射嵌入、两层一元分区、代表元选择和原始约束误差计算；空宿主、小宿主及孤立变量均已处理。

任意 s≥2、c≥1 的高色数线性 s-图现在有完整的有效构造。先以抽屉原理建立不可满足的完整染色约束，再使用线性提升；取实际约束支持集为边得到线性图。明确顶点数上界与有限编码最小元给出可执行的输出定义。

有理变换的有限族部分已完成：一次混合树的真实密度等于 Ψ₁，迭代同时保持所有测试坐标并集大小为 k−1 的测试系统。输出是先于测试系统确定的可计算有限族，输入阶数可变、孤立顶点保留，每个输出都排除原始有限族的相应 join 类。最终收成一张禁图的选择器仍在进行。

顶点—对分支完成了保持每个条件度数的实际缩减，并以同一个有限样本规模处理任意原始颜色类大小。所有轮次的条件概率、坏颜色比例、拼接碰撞和 Ramsey 步骤均已证明，因此约化图的 deficient 容量上界已经闭合。原始宿主到约化图的抽取和完整转移仍在进行。

Tóth 有限图乘积的独立邻域论证也已实际证明，用于后续根标号选择；没有把文献结论当作公理。

## 验证

统一验证覆盖 **801 个模块、101,788 行生产 Lean 源码、4,222 项主要声明和 4,230 项陈述查询**。本阶段新增 72 个数学模块、6,800 行源码、439 个公开声明（含 332 个定理）。76 个模块从源码重新编译，另有 725 个基线数学模块逐一核对源码与产物哈希。全部零警告。独立空环境内核重放耗时 126.161 秒，依赖导出 558,113,928 字节。sorry、admit、sorryAx、自定义 axiom、native_decide、unsafe 的生产源码检查均为零；只使用 Classical.choice、Quot.sound、propext。

## 剩余范围

普通密度、完整一致密度、三阶单禁图直接码度、超图删除和主要多项式算术结论保持完成。尚需完成一般有理变换的最终单图选择、一般最小码度对应、顶点—对宿主上界与转移、cherry 表征与有向单图构造和转移，以及余下测试系统归约、零密度结论和三阶根式改写。**此版本不是全文完成声明。**

此冻结版本不包含冻结后继续开发的源文件；那些证明将在后续版本统一核验。


## 历史阶段记录

当前完成范围以上文为准。

# 第三十六阶段：实际删除引理与变换的算术结论

## 本阶段闭合的结论

一般超图删除引理已完整证明：对 k≥3 的有边有限目标，少量实际单射拷贝可以通过删除少量原始边消除。分部版本先由实际正则层级和计数构造得到，再通过原图克隆、显式碰撞误差与删除投影推出普通版本。目标孤立顶点得到保留。有限族删除及任意坐标测试下的实际超饱和随后闭合。

一般阶数、少一个测试坐标的 join 类，其实际密度容量等于 Ψ_q。上下界都使用实际有限超图，并处理数据类大小、取整、混合边和碰撞误差。线性大盒命中构造也已完成：选出的元组两两至多在一个坐标相同，每个足够大的直积盒均被命中；显式有限大小和可执行的有限搜索都已给出。

顶点—对分支证明了真实宿主密度的调色板下界。支持集条件度数、根扩张容量公式、整数复制与实际随机面染色均已连接。上界和完整转移仍在继续，此版本不把下界称为完整表征。

Φ 的主要算术命题已完整证明。严格凹性给出真实唯一极大点，消去最高次项得到次数至多 k−1 的逆多项式，唯一相关实根恢复原参数。代数性双向保持，两个最小多项式次数相差至多 k−1 倍，超越性随之保持。三阶有理阈值使用实际可计算的 q 与有理像值，并证明它们等于原始定义的 Φ；q 可以超过任意给定下界。

## 验证

本次统一验证覆盖 **729 个模块、94,914 行生产 Lean 源码、3,783 项主要声明和 3,791 项陈述查询**。新增 105 个数学模块、10,858 行数学源码、670 个公开声明（其中 506 个定理）；新增模块与总入口均完成源码编译，623 个基线数学模块的源码和产物哈希不变。全部零警告。独立空环境内核重放耗时 121.261 秒，导出依赖闭包 546,798,971 字节。源码检查中 sorry、admit、sorryAx、自定义 axiom、native_decide、unsafe 均为零；只使用允许的 Classical.choice、Quot.sound、propext。

## 仍在进行

普通密度、完整一致密度与三阶单禁图直接余度分支保持完成。下一步是一般有限族有理分支的最终单图选择与一般最小余度对应、顶点—对上界及转移、cherry 表征与转移及序列、余下测试系统归约/零密度情形，以及三阶根式表达的显式改写。

后续已经写出的约束系统线性提升、有限族迭代等未纳入此冻结版本，待下一次统一核验。**此版本不是全文完成声明。**


## 历史阶段记录

以下保留之前阶段的说明，当前完成范围以上文为准。

# 形式化进度与验证说明

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

## 第三十五阶段：一般一致密度已完整闭合

对非空有限禁图族 F，各成员为有边的有限简单 k-图，k≥3；当 q 达到从有限输入计算出的论文阈值时，实际构造的单图 H 满足

\[\pi_{\mathcal L_k}(H)=\Phi_{q,k}\bigl(\pi_{\mathcal L_k}(F)\bigr).\]

`UniformPaletteTransfer.uniformDensity_effectiveGraph_eq_phi` 是这个等式的最终无条件入口。`effective_uniform_transfer` 同时保留 H 的非空边和根面二分性质。这里的密度通过原始超图的实际坐标测试定义；最终定理不接受正则分划、约化图提取、嵌入提升或密度表征作为外部假设。


统一验证覆盖 **624 个模块、83,949 行生产 Lean 源码、3,113 项主要声明和 3,121 项陈述查询**。本阶段新增89个数学模块、10,298行源码、393个公开声明，其中313个定理。新增源码及总入口全部完成源码编译；其余534个基线数学模块的源码和产物哈希均保持一致。所有编译和陈述查询零警告。全部主要声明及其传递依赖通过独立空环境内核重放，耗时112.623秒，导出闭包517,974,255字节。只使用允许的 `Classical.choice`、`Quot.sound`、`propext`；源码中的 `sorry`、`admit`、`sorryAx`、自定义 `axiom`、`native_decide` 和 `unsafe` 均为零。固定Lean 4.35.0-rc2、固定依赖、默认心跳和 `-j1` 均保留。详见 `verification/phase35-audit-summary.json`、`phase35-semantic-review.json` 和 `source-compilation-phase35.json`。

### 全文剩余工作

普通密度分支、上述一般一致密度分支，以及三阶单禁图的直接余度构造已经完成。还需完成顶点—对密度分支、一般阶数同时有限族的有理变换与最小余度、cherry 分支和序列、尚余测试系统归约/零密度情形，以及 Φ 的代数逆、代数次数界和有理阈值。后续正在证明真正的超图删除引理及相关局部修复，工程没有将这些结论作为自定义公理或最终定理假设。

本版本是可独立核验的一致密度完成节点，**不是全文完成声明**。

## 历史阶段记录

以下保留各阶段当时的完成范围和限制；当前状态以上述第三十五阶段说明为准。

## 已完成的范围

本工程已经完成论文**定理 1.1 的 ordinary 分支**：对非空有限禁用族 \(\mathcal F\)，各成员为有边的有限简单 \(k\)-图，\(k\ge3\)，顶点数至多为 \(h\)，当 \(q\ge Q(k,h)\) 时，实际构造的单个普通超图满足

\[
\pi(H_{\rm ord})=\Phi_{q,k}\bigl(\pi(\mathcal F)\bigr).
\]

这一等式同时具有标准整数极值序列除以 \(\binom nk\) 的极限形式。构造直接接受实际禁用图族，自动计算顶点数上界与原稿阈值 \(Q(k,h)\)，不需要知道输入密度的数值。阈值的自然数算法已证明与原定义精确相等。

此前已完成的内容包括**定理 4.25 的直接余度构造及其证明**、**命题 7.1 中关于有理变换 Ψ 的部分**、完整根删除类容量、严格上界及有界诱导障碍。第四至第七阶段完成了混合核、乘积独立集界、重坐标截面、精确团边缘分布、最优权重矩估计和坐标预算。第八阶段的**乘积选择命题 `fu-prop:selector`**从原稿条件直接推出某个完整因子属于根删除类，包含零权重颜色。

第九阶段完成了**可计算有限目录、覆盖颜色对的 guards 和实际有限乘积障碍**，并把 ordinary 版本转成了实际有限简单 `k`-图。原稿的 \(Q(k,h)\)、目录基底的 \(N+q^2\) 颜色上界和抽样权重的固定分母 \(q^2\) 均保留。第十阶段通过实际克隆抽样、稠密 box 和 blowup 嵌入，证明普通 Turán 密度接口并闭合上述 ordinary 主定理。第十一阶段完成 **general 分支的面着色实现引理 `fu-lem:face-compiler`**，包括实际有限超图、全标签二分和所有顶点顺序下的根类着色排斥。

第十二阶段定义实际坐标测试密度，完整证明随机面着色给出的 **uniform palette 下界**，并构造单图 \(H\)，证明其 deficient face-palette 容量等于输入容量的 \(\Phi_{q,k}\) 变换。该容量值已证明不超过 \(H\) 的实际 uniform 密度。第十三阶段完成该上界中的全部有限 reduced graph 步骤：任意非空有限类大小的压缩、同时避开坏集、多轮抽样、Ramsey palette 提取及最终容量上界。完整 uniform 等式仍需原始超图到 reduced graph 的正则性与嵌入桥；vertex–pair、cherry 的完整密度转移仍待后续证明。

第十四至第十八阶段已证明实际 clique 密度转换、共同面正则性、复杂形与实际多层 profiles 的计数，以及明确误差预算下保留孤立顶点的实际嵌入。实际 profile 体积、共同标签清理和单测试到多测试转换已接通。第十八阶段进一步完成多颜色共同正则化、依赖实际粗分划参数的两级正则化、实际密度变化的总异常预算，以及通过少量上层改色使全部细 polyads 正则的近似。第十九阶段完成实际 cell 的等分正则拆分。第二十阶段已把它组装成参数预先给定的完整兼容多层体系：各层具有指定倒数目标密度、精确等分和所需正则性，全部完整 profiles 都有实际实现，并满足统一体积界；在明确的各前缀计数预算下，还能精确保留给定的低层分划并继续加层。

第二十一阶段把宿主正则化接回实际多层体系：先用完整局部 profiles 编码全部初始标签，再正则化并写回新的兼容体系。原有低层标签值保持不变，被替换层细化旧层；实际 polyads、坏赋值集合和粗细密度变化集合精确对应，统一复杂度界先于所有实际输入。细化边界上的旧颜色也已得到正则性传递及保留旧颜色的等分拆分。此外，并测试放大已接入实际逐面计数，能在明确重叠二阶矩假设下先选顶层容差、再选低层密度和测试数。

第二十二阶段已从低层正则性证明这一重叠界，并闭合所需参数顺序下的强计数。复制面外指标得到真实的低层双复杂形；局部单射的类型拉回保持密度、边界和全部测试，其计数精确等于纤维两两交集之和。由局部和双复杂形的计数得到重叠上界，再累积顶层约束，最终证明至少一半的密度乘积计数，且顶层误差先于任意正的低层密度选定。实际 shadow 的指数、单点密度为一和孤立点体积因子均已接通。重复类型的实际顶点碰撞有锐生日界，并通过预先选择的阶数阈值构造正比例大小的实际有限嵌入族，其数量至少为密度乘积预测值的四分之一。

第二十三阶段已经构造原稿实际使用的初始分划：在固定 core 外保持邻域 membership 颜色，切出等大的实际顶点块，将 core 与余项合并为实际 exceptional 集，并证明块数、整除性和丢弃比例。块数尺度 K 先于后选整除常数 D；宿主阈值随后选定，仍先于所有实际宿主和标签。在这些块上显式放置唯一标签，得到完整初始 hierarchy 的精确等分、任意正误差正则性和精确 profile 体积。另已证明坐标子类限制对实际 relations、边界和标签的精确传递；秩至少二时测试数保持不变，正则误差按实际边界比例增长。局部标签改动到完整 profiles、cells 和边界的数量界，以及先于实际体系选择的统一小改动容差也已接通。顶层改动按旧实际边界归一化，保留顶层误差先于低层密度的参数顺序。

第二十四阶段已把任意实际密度的正规旧颜色近似为统一倒数密度的新颜色。整数颜色运输、指定大小的随机拆分和实际改标签共同给出精确商余大小、全部新色非空、同一目标密度处的正则性及明确的解码错误界。新颜色数 M 可以先于后来要求的正规误差 γ 选择，并满足指定整除条件；随后选择源误差和顶点类阈值，仍先于全部实际输入。这个构造已经拼接为真实的新 hierarchy 层，旧低层标签精确保留。近等分与完整 profile 双边体积的小改动稳定性，以及顶点细化后重复父类型的实际质量预算，也已证明。

第二十五阶段已实际构造任意宿主颜色的正则修复，并给出独立指定的总改色预算。源误差可以先于测试数、边界体积、秩和指标集选择。逐边界解码误差已接到整个实际面；跨轮误差明确累计两轮标签损失和低层 profile 改动。兼容的全局 profile decoder 已由局部 decoders 实际构造，共享子面使用同一解码。

加层端点现在只需旧层的正则性和既有 profile balance，不要求精确商余等分，也不重新支付旧层当前正则误差的计数预算。新证明只对新增秩做实际计数，得到新 balance 误差为旧误差加“新面数×新误差×新 profile 数”。新层具有精确商余大小，整体保留近等分、正则性、完整 profile 体积控制及局部和全局解码预算，取输出 balance 误差小于 1 时，可以继续供应下一秩的体积输入。

第二十六阶段已证明源正则性在低层解码修改后传到新细边界，明确保留细边界体积所产生的误差条件，并直接在新实际密度处得出正则性。它已接入同一次实际加层；实际宿主修复端点从原始颜色出发，输出同一层的正则性、近等分、balance、新秩精确大小，以及“真实修复成本＋拆分错误”的原始颜色全局预算。真实最终 hierarchy 的每个中间截断现有精确累计 balance 公式，一次最终预算即可供应每层的正体积。

第二十七阶段已完成同名颜色的指定整数大小重平衡、概率目标舍入与实际不交细胞 discrepancy 汇总，并将它们接成同一个实际全局颜色函数。粗细能量差控制真正的改色数，随机测试误差不加入编辑成本。异常细胞版本保持坏点原色；小细胞和逐色不正则细胞的实际赋值质量供应粗胞误差预算。统一面测试端点先于细标签界和测试数选择源误差及能量容差，再从给定实际粗细结构、粗胞体积下界、弱细正则性与能量差得到所需重着色。

第二十八阶段将固定能量阈值公开到定理签名，并在初始 hierarchy 的捕获和实际吸收中保留原始能量差。小粗胞改为常色，额外编辑成本由真实点数支付，因此最终颜色正则性不再要求所有非空粗胞都有体积下界。任意粗细测试函数通过有限盒最大值取得统一阶数阈值；同一次 two-scale 宿主构造供应弱细正则性和能量差，再给出同一组实际新颜色在全部粗 polyads 上、按新实际密度的正则性及逐面的编辑预算。

第二十九阶段已补上源变化时的能量稳定性、允许逐轮改色的累计账本，以及近似解码下层 hierarchy 的单步能量控制。实际编辑点通过重编辑胞计数控制弱正则性异常质量，没有胞数损失。它们已接回上一阶段的同一实际宿主近似，并明确支付新源的额外能量及弱正则性损失。

同一份宿主近似现在能同时满足预先给定有限范围内的最终完整配置，并接入实际下一层构造：完整字母表、各秩误差、测试数和 balance 预算都可由粗尺寸及之后选择的允许配置决定。构造保留同一粗细分划、吸收 hierarchy 和新颜色源，对任何满足条件的兼容正则平衡前缀给出真实下一层及原始源的逐面解码误差界。

第三十阶段已实际构造有界等大单色 child classes，并为任意旧一元标签构造零错误解码、balance 为零的一元基例。父映射不要求全局单射；实际标签、子面限制、任意 child profile 对应的局部旧 profile，以及无碰撞面的正则性切片均已接通。

对任意下闭的预指定正则面族，现已构造完整的正则、近等分、平衡层次，逐点保留该面族的原标签。应用于无父类碰撞面族后，得到真实的碰撞面全秩补全、整个旧 pullback 的精确 refinement 和所有完整 profile 的实际非空性。旧层次的足够强正则性与真实边界体积比例仍为输入，阈值允许依赖预给 child 索引集。

同一兼容 decoder 的误差已传到全部实际 constituent 能量；从明确有界的单步构造条件出发，现能真正构造可达有限停止三元组，同时计入解码和改色损失。这一步不再接收预给序列，但仍需实现保持全部正则、平衡、初始捕获等条件的宿主适配单步构造，且停止过程中顶点系统固定。

第三十一阶段已从任意初始一元标签及任意 pair-colour host 实际构造同一份二阶层次和 decoder。颜色数 M 先于任意最终正则误差、balance 误差及测试数函数选择；子类数量界先于后选整除常数，阶数阈值先于实际宿主。同一 Q 满足初始一元捕获、正则性、精确商余等分、近等分、全局 profile balance 和全部完整 profiles 非空。真实宿主在保留 child-crossing pairs 上的解码误差为 2E/R²≤ν+n/R；其中父类型碰撞由 n/R 明确支付，旧错误不乘子面数量。同一子类内部的点对不在该计数域中，丢弃顶点的边损失另按原宿主体积计费。完整 selected/collision hierarchy completion 的阈值也已改为只依赖 child 数量界，先于实际 child index type。

第三十二阶段已从任意实际三元源出发，构造真实的“扩展或平均能量增量”二择。小增量分支在同一二阶 P 上构造正则源 g，再构造截断恰为 P 的三阶 R，保留正则性、近等分、balance、新层精确大小及原源解码总错误界 (ν+2c/M₃)Fh³；若 P 精确等分，则同一个 R 全层级精确等分。大增量分支返回原源上的实际共同细分 A，平均能量差严格超过 (ν/(c+1))²F，F 为实际三元面数。所有实际三元边界体积由原二阶 balance 推出，分母为 M₂³；源误差先于下层字母表、测试数与索引数量界选定。

同一原宿主上的实际 patch 势函数现有精确恒等式 ΔEhost=k!hᵏ/Noldᵏ·ΔEfamily，像外项严格抵消。结合真实保留量与 crossing triple 数，大分支给出独立于子类数的严格增量 δ²(2/9)(1−ρ)³。固定域实际 patch 状态与有界可达停止已经证明。第三十三阶段已补齐实际几何修复、共同 decoder 及给定嵌入链的累计丢弃账本；当时未闭合的固定参数三元源迭代已在第三十四阶段完成。另已将二阶解码源延伸到整个原宿主，全部实际改色满足 2E/Nold²≤ν+1/m，且像外保持原色；不宣称例外集合上的正则性。

第三十三阶段已把实际高增量细分 A 修复成下一份二阶正则、精确等分、近等分和平衡层次 Q，同时构造等大 child classes、实际父映射、联合顶点嵌入、pair decoder 及全旧域源 L′。端点允许任意有限有序父指标类型；新字母表 M 先于任意最终误差和测试函数，类数界 U 先于后选整除要求 D，旧类阈值 N 先于所有实际输入。同一个 Q 精确保留初始一元标签，并在任意外部原宿主、像外分区和三元源 H 给出之后仍满足全部能量结论。

实际 raw triple-profile decoder 的错误集合包含于真实 pair 编辑的 cofaces 与父碰撞图之并，错误质量≤3ξ+6/m，因此同一未改动 H 上的能量损失≤6cξ+12c/m。这里 c 是原三元源的颜色数，raw pair 字母表 T 不进入损失；新 Q 对 raw profile 的恢复是近似解码。若 A 捕获旧二阶 P，则实际 old/raw/repaired patch 构成数值 FixedHostState.Step；真实高 gap、保留量和预算条件下，修复后仍有严格 G/2 增量。对给定真实逐轮嵌入链，还已证明丢弃集合不交分解、总丢弃数精确相加及原宿主失边质量界。

第三十四阶段已把这些实际构造接成固定参数的有限三元源迭代。初始几何、真正的低/高分支、前向复杂度界、反向类阶阈值、整除性、初始捕获和累计保留量均已在同一个实际不变量中维护；每个高分支有严格 (ν/(c+1))²/72 增量，统一停止界先于实际输入。最终同一个 S、H′ 满足原宿主编辑质量≤ν、真实遗漏域质量≤3ρ+3/m，以及二者实际并集质量≤ν+3ρ+3/m。完整三阶等分平衡 hierarchy 和最终全向量安排仍待完成，因此 hierarchy 前缀仍记到二阶。

剩余主线是把实际构造推进到一般多秩，联合供应准确解码同一高秩宿主 hierarchy 的正则平衡前缀及全部单步不变量，并由真实多层构造证明最终参数的有限允许范围。不能只靠增大字母表来满足任意下降的容差函数，也不能把任意顶点切分当作实际边界体积比例的证明。之后还需 actual host 到最终 reduced 对象的整合和完整 uniform 密度等式。最新证明地图见 [phase34-actual-source-stabilization.md](phase34-actual-source-stabilization.md)。

对任意有边的有限 3-图 F 和任意自然数 q，已经形式化证明：

\[
\pi_{\mathrm{co}}(D_q(F))
=\Psi_q(\pi_{\mathrm{co}}(F)),\qquad
\Psi_q(a)=1-\frac{1-a}{1+q(1-a)}.
\]

代码还包含 q=0 的恒等情形。这里的 D_q(F) 是实际递归定义的有限超图；顶点集保留孤立点，边是无序的三元集合，嵌入要求单射且保边。

## 证明如何闭合

1. **构造和障碍。** 定义全部根副本、附加副本和连接边，证明点数与边数的通用递推式，以及 D_q(F) 不能分为 q 个独立集和一个 F-free 部分。
2. **下界。** 定义实际的 join 构造，计算各类点对的余度，证明取整只造成至多 2 的绝对误差，并在宿主阶数趋于无穷时消去该误差。
3. **上界。** 证明删点后的余度损失、有限次选择互不相交副本的贪心引理，以及公共邻域内的附加副本嵌入。把严格密度余量转化为具体的宿主阶数截断。
4. **密度定义。** 先用任意大 F-free 宿主定义上确界；再定义整数极值量，证明有限归一化值与该极值量除以 n 相同。
5. **极限。** 通过独立抽样、Hoeffding 不等式和有限并事件估计，证明固定样本规模的余度保持定理，再证明整数极值序列除以 n 收敛到上述上确界。最终定理没有残留的抽样假设。

这五部分都包含 Lean 证明。中间的 `_of_sampling` 引理是明确带前提的通用蕴含；最终输出使用已证明的 `sampling_statement` 消去了这个前提。

## 主要入口

| 内容 | Lean 声明 |
|---|---|
| 由有限输入计算阈值的 ordinary 总入口 | `SingletonTransfer.OrdinaryTransfer.effective_ordinary_transfer` |
| ordinary 单图转移 | `SingletonTransfer.OrdinaryTransfer.density_graph_eq` |
| ordinary 构造图的标准极限 | `SingletonTransfer.OrdinaryTransfer.tendsto_extremalNumber_graph` |
| 普通密度与同态禁容量接口 | `SingletonTransfer.OrdinaryDensity.density_eq_ordinaryDeficientCapacity` |
| 直接余度恒等式 | `SingletonTransfer.Direct.density_direct_eq` |
| 论文的极限形式 | `SingletonTransfer.Direct.direct_codegree_limit` |
| 分拆障碍 | `SingletonTransfer.Direct.no_joinPartition` |
| 边数递推式 | `SingletonTransfer.Direct.graph_edges_card_succ` |
| 无条件抽样定理 | `SingletonTransfer.CodegreeSampling.sampling_statement` |
| 标准整数极值序列的收敛 | `SingletonTransfer.CodegreeDensity.tendsto_extremalNumber_div` |
| Ψ 的复合公式 | `SingletonTransfer.psi_comp` |
| 生成的有理数域相同 | `SingletonTransfer.psi_subfield_closure` |
| 代数性等价 | `SingletonTransfer.isAlgebraic_psi_iff` |

## 已核验的具体例子

从一条三元边出发，D_1 有 **33 个顶点、38 条边，余度密度为 1/2**。对一般 q，所得密度为 q/(q+1)。这是完整的无条件例子。

对论文的 F_{3,2}，D_1 的 **135 个顶点、233 条边**已经直接核验。密度 3/5 的推论明确以前提 `density f32 = 1/3` 表示所引用的外部基准定理；该基准定理本身尚未在本工程中证明。这里没有把它声明成公理。

## 第二阶段：ordinary 根构造的容量

对有限非空颜色集上的 k-ary palette P，q>0、k>0 时，已经证明

\[
\lambda(R_q(P))=\Phi_{q,k}(\lambda(P)).
\]

这里的 R_q(P) 是实际定义的有限关系：保留 P 的数据元组，添加 q 个根，并加入所有含根且不重复任何根的元组。证明包括概率单纯形上的最大值存在性、同态推送权重、元组与根位置分配之间的明确双射，以及用两两平均和紧致性证明的根权重均衡不等式。

普通超图版本只复制数据顶点，保留同样的 q 个根。删除重复数据顶点的元组后，得到实际的无序 k-图。形式化的误差估计为

\[
\lambda(R_q(P))-\frac{\binom{k}{2}}{L}
\le\lambda\bigl(\operatorname{simpleRootExtension}(P^{(L)},q)\bigr)
\le\lambda(R_q(P)).
\]

这给出任意精度的普通超图近似。第二阶段的接口采用 k²/L，第四阶段已证明上述精确二项式系数误差，并保留原有接口。数据复制保持每一个 forbidden palette 的同态禁性质。

对任意非空指标族 P_i（每个颜色集有限且非空），还证明了

\[
\sup_i\lambda(R_q(P_i))
=\sup_{i,\,L\ge1}\lambda\bigl(\operatorname{simpleRootExtension}(P_i^{(L)},q)\bigr)
=\Phi_{q,k}\!\left(\sup_i\lambda(P_i)\right).
\]

当 P_i 对称时，普通构造对应实际的无序超图。一般 k-图与对称 rainbow palette 的双向对应、以及 k! 的加权归一化均已证明。

| 新增内容 | Lean 声明 |
|---|---|
| 超图与 palette 的加权对应 | `KGraph.weightedValue_toPalette` |
| 根权重均衡 | `RootBalance.elementary_le_uniform` |
| 实际根构造的容量恒等式 | `Palette.lagrangian_rootExtension_eq_phi` |
| 只复制数据的碰撞误差 | `Palette.weightedValue_simpleRootExtension_blowup_ge_choose` |
| 实际无序超图的任意精度近似 | `KGraph.exists_rootBlowup_lagrangian_approx` |
| 普通构造族的上确界公式 | `Palette.ordinaryRootFamilyCapacity_eq_phi` |
| Φ 的连续性与严格上界 | `continuous_phi`、`phi_lt_one` |

表中名称均位于 `SingletonTransfer` 命名空间。详细证明对应见 `ORDINARY-ROOT.zh-CN.md`。

上述第二阶段结果针对明确构造出的扩张及其数据 blowup。第三阶段已经把它们接到完整的根删除类上。

## 第三阶段：完整根类与有限障碍

`Deficient A P` 已按禁用同态定义；`RootClass A q P` 使用实际的至多 q 个根的删除集合，并要求允许元组不重复任何根。每个根类成员都被显式地单射同态映入删根后数据部分的完整根扩张，包括数据为空的情形。

在一般 palette 类和对称 rainbow 类中，分别证明了

\[
\sup_{T\in\mathscr C_q}\lambda(T)=\Phi_{q,k}(\alpha),
\qquad \alpha=\sup_{P\in\mathscr D}\lambda(P).
\]

两种情形的 deficient 上确界分别定义，没有混用。公式要求 q>0、k>0，且每个禁用成员至少有一个允许元组。普通下界由实际的简单数据 blowup 给出。

在每个禁用成员都有允许元组的前提下，随机同态的有限求和证明给出：若禁用族包含一个有限 rainbow 成员 J，且其允许元组数为 m>0，则

\[
\alpha\le1-\frac1m<1.
\]

结合已证明的 Φ 严格上界，q>0、k≥2 时根类容量也严格小于 1。独立赋值保留所有源颜色，因此论证包含孤立颜色。

若每个禁用成员至多有 h 个颜色，任意不属于根类的有限 rainbow palette 都有一个不属于根类的诱导子结构，其颜色数至多为

\[
h\sum_{j=0}^{q}h^j.
\]

有限分支递归及这个精确几何和上界均已证明。还得到等价的有限判据：检查该规模以内的所有诱导子结构即可确定是否属于根类。

| 新增内容 | Lean 声明 |
|---|---|
| 随机同态存在性 | `Palette.exists_hom_of_card_mul_missing_weight_lt_one` |
| 禁用族容量的定量缺口 | `Palette.deficientCapacity_le_one_sub_inv_card` |
| 根类的实际单射表示 | `Palette.rootClass_iff_exists_rootExtension_hom` |
| 一般 palette 的完整根类容量 | `Palette.rootClassCapacity_eq_phi` |
| 普通超图的完整根类容量 | `Palette.ordinaryRootClassCapacity_eq_phi` |
| 根类容量严格小于 1 | `Palette.rootClassCapacity_lt_one`、`Palette.ordinaryRootClassCapacity_lt_one` |
| 有界诱导障碍 | `Palette.exists_bounded_induced_obstruction` |
| 诱导子结构的有限判据 | `Palette.rootClass_iff_small_induced` |

详细假设、证明结构和边界情形见 `ROOT-CLASS.zh-CN.md`。

## 第四阶段：加权准备与混合核

已完成原稿的三个准备结论：

1. **rainbow 复制。** 实际复制对象 \(P^{[L]}\) 映到 \(P\)，且 \(\lambda(P)-\binom{k}{2}/L\le\lambda(P^{[L]})\le\lambda(P)\)。固定根、只复制数据的逼近也达到同样的常数。
2. **最小最优支撑。** rainbow palette 的最优权重可选为支撑最小；这个支撑诱导出实际的 pair-covered palette，Lagrangian 不变，并且每个剩余颜色权重都为正。覆盖元组完全位于这个支撑内。
3. **驻点。** 实际求导和 Euler 恒等式给出每个正权重颜色的 \(k^{-1}\sum_sD_s(x)=\lambda(P)\)。rainbow 情形还得到 \(\lambda(P)\le(1-w(x))^{k-1}\)。

`Palette.exists_pairCovered_rainbow_approx` 将它们合并：对任意 \(0\le a<\lambda(P)\)，构造一个带正最优权重、pair-covered 的 rainbow palette \(Q\to P\)，仍满足 \(a<\lambda(Q)\le\lambda(P)\)。

随后完成了原稿 `fu-lem:kernel`。对正概率权重、\(0<\varepsilon\le1/3\) 以及每行每列缺失质量至多为 \(\varepsilon\) 的有限关系，存在实际的非负、支持在该关系上的双随机核，其零均值算子界为 \(3\varepsilon\)。对称关系还能取对称、自伴随的核。

这里已经证明加权 Hall 条件到实际运输矩阵的存在性、精确边缘和、加权 Schur 界与核补足过程；最终定理没有保留运输存在性的前提。运输证明由有限凸包分离得到实际凸组合系数，也包含总需求为零的情形。

独立集与交叉独立集估计也已完成：

\[
\mu(B)\le\frac{\rho^2}{\mu(A)}\quad(\mu(A)>0),
\qquad
\mu(A)\le\frac{\rho}{1+\rho}\quad(\rho\ge0).
\]

`WeightedKernel.meanZeroBound_pi` 对实际的有限乘积权重与乘积核证明了相同的零均值算子界。每个坐标可使用不同的有限颜色集。证明从两因子的正交分解出发，按指标集大小归纳，常数不依赖因子数。`cross_mass_le_pi` 和 `independent_mass_le_pi` 因而给出原稿 `fu-lem:cross` 的全部乘积结论。

| 新增内容 | Lean 声明 |
|---|---|
| 精确 rainbow 复制误差 | `Palette.lagrangian_rainbowBlowup_bounds` |
| 实际的 pair-covered 最优诱导支撑 | `Palette.exists_pairCovered_induced_optimum` |
| 平均条件度数的驻点等式 | `Palette.average_conditionalDegree_eq_lagrangian` |
| 合并复制、支撑与驻点 | `Palette.exists_pairCovered_rainbow_approx` |
| 加权 Hall 运输定理 | `WeightedKernel.exists_transport_of_hall` |
| 完整混合核引理 | `WeightedKernel.exists_mixingKernel` |
| 对称、自伴随核 | `WeightedKernel.exists_symmetric_mixingKernel`、`WeightedKernel.exists_selfAdjoint_mixingKernel` |
| 单核的独立集与交叉独立集界 | `WeightedKernel.independent_mass_le`、`WeightedKernel.cross_mass_le` |
| 实际有限乘积的共同算子界 | `WeightedKernel.meanZeroBound_pi` |
| 任意有限乘积中的独立集界 | `WeightedKernel.independent_mass_le_pi`、`WeightedKernel.cross_mass_le_pi` |

详细假设、乘积部分的具体范围和证明对应见 `WEIGHTED-PRODUCT.zh-CN.md`。

## 第五阶段：重坐标截面与精确团边缘分布

原稿 `fu-lem:heavy-section` 已由 `WeightedKernel.exists_heavy_coordinate_section` 证明。对实际有限乘积中的非负双随机核，设每个坐标的零均值算子界至多为 \(\rho>0\)。若独立集 \(F\) 的质量 \(\alpha\) 满足

\[
\alpha\ge24\rho^2,
\]

则存在实际的坐标 \(i\) 和颜色 \(a\)，使

\[
\mu_{-i}\{y:(a,y)\in F\}
\ge\frac14\left(\frac{\alpha}{\rho}\right)^{3/2}.
\]

这里的指数是实数幂，\(24\)、\(1/4\) 和 \(3/2\) 都与原稿一致。证明从实际有限求和建立单坐标投影与正交分解，证明高阶余项的 \(\rho^2\) 算子界，再得到

\[
\alpha^2\le\rho W+\rho^2\alpha,
\qquad
\mathbb E g^4\le M^2W+3W^2,
\qquad
W^4\le\alpha^3\mathbb E g^4.
\]

\(M\) 取所有坐标截面质量的实际最大值，最终标量推导给出 \(\alpha^3\le16\rho^3M^2\)。两个方向的混合项分别证明为零，因此不要求核对称；不同坐标可使用不同的有限颜色集，也允许零权重。高阶收缩、四阶矩和最大值存在性均由上述定义与假设推得。

原稿 `fu-lem:exact-marginals` 已由 `Palette.exists_exact_clique_marginals` 证明。设 \(P\) 是 rainbow 的 \(k\)-ary palette，\(\mu\) 是概率权重，且每个正权重颜色满足

\[
\frac1k\sum_sD_s(x)\ge1-\delta.
\]

当 \(2\le k\le u\) 且

\[
k!\,u\binom uk\delta<1,
\]

存在有序完全对称 rainbow \(u\)-团上的实际概率分布 \(\nu\)，使

\[
\sum_{t:\,t_j=x}\nu(t)=\mu(x)
\qquad\text{对所有位置 }j\text{ 和颜色 }x.
\]

定理证明了 \(\nu\) 非负、总和为一，且在团以外为零；零权重颜色也包含在边缘等式中。\(k\ge2\) 的形式化范围覆盖论文的全局假设 \(k\ge3\)。最优权重版本 `Palette.exists_exact_clique_marginals_of_optimal` 使用驻点等式自动提供条件度数假设，其参数条件为 \(k!u\binom uk(1-\lambda(P))<1\)。

成团概率的证明保留精确计数 \(k!\binom uk\)：固定位置落在单射像内时，失败概率为 \(1-D_s(x)\)；不在像内时为 \(1-\Lambda_P(\mu)\)。对固定位置求和，再用团事件的置换对称性和并事件界，得到每个正权重颜色的条件成团概率严格大于 \(1-1/u\)。随后通过经验分布的有限凸包分离得到实际凸组合，对元组的循环移位取平均，构造具有精确边缘的分布。最终结论不保留分数匹配或运输存在性的前提。

| 新增内容 | Lean 声明 |
|---|---|
| 实际乘积中的高阶收缩 | `WeightedKernel.higherLevel_bound` |
| 独立集的谱不等式 | `WeightedKernel.independent_spectral_lower_bound` |
| 独立坐标和的四阶矩界 | `WeightedKernel.fourthMoment_coordinateSum_le` |
| 完整重坐标截面引理 | `WeightedKernel.exists_heavy_coordinate_section` |
| 精确常数的条件成团概率 | `Palette.fixedSuccess_completeTuples_ge` |
| 抽象有限元组的精确边缘 | `WeightedKernel.exists_exact_marginals` |
| 完整精确团边缘引理 | `Palette.exists_exact_clique_marginals` |
| 最优权重下的团边缘分布 | `Palette.exists_exact_clique_marginals_of_optimal` |

第五阶段完成了加权乘积部分的四条基础引理：混合核、独立集界、重坐标截面和精确团边缘分布。这里的四阶矩估计用于重截面引理；第六阶段继续处理最优颜色权重的矩。

完整证明对应、抽样定义和边界情形见 `HEAVY-SECTIONS-CLIQUES.zh-CN.md`。

## 第六阶段：最优权重矩估计

原稿 `fu-lem:moments` 已由 `Palette.optimal_weight_moment_bounds` 证明。令

\[
c=\binom{k}{2},\qquad
A=3k\left(\binom{k}{3}+\binom{k}{4}\right)+1,\qquad
\gamma=1-\frac cq+\frac A{q^2}.
\]

设 \(P\) 是有限 rainbow 的 \(k\)-ary palette，\(k\ge3\)，\(\mu\) 是达到其 Lagrangian 的概率权重。如果

\[
q\ge2c,\qquad q\ge2A,\qquad \lambda(P)>\gamma,
\]

则对每个颜色都有

\[
\mu(x)<\frac{k}{q},\qquad
\sum_x\mu(x)^2<\frac1q.
\]

形式化只使用这两条关于 \(q\) 的下界，保留了原稿的 \(c\)、\(A\) 和严格不等式。主接口允许实数 \(q\)；`Palette.optimal_weight_moment_bounds_nat` 给出自然数 \(q\) 和原稿整数参数条件的版本。结论包含零权重颜色。

最大权重估计由此前证明的 \(\lambda(P)\le(1-\mu(x))^{k-1}\) 和有限几何和得到。平方和估计则从实际的独立颜色抽样出发，证明三种碰撞概率：

- 一对不同位置颜色相同的概率是 \(\sum_x\mu(x)^2\)；
- 两个碰撞共用一个位置时，交事件的概率是 \(\sum_x\mu(x)^3\)；
- 两个碰撞涉及四个不同位置时，交事件的概率是 \((\sum_x\mu(x)^2)^2\)。

对这些事件应用已经证明的两项 Bonferroni 不等式，并分别计算相交位置对与不相交位置对的贡献，得到

\[
\Lambda_P(\mu)\le
1-\binom{k}{2}\sum_x\mu(x)^2
+3\binom{k}{3}\sum_x\mu(x)^3
+3\binom{k}{4}\left(\sum_x\mu(x)^2\right)^2.
\]

最大权重估计控制后两项，参数条件保证所需系数为正；若平方和至少为 \(1/q\)，这个不等式就与 \(\lambda(P)>\gamma\) 矛盾。全部概率都用有限乘积权重求和定义，二项式系数来自实际的坐标对计数。

还接上了后续坐标预算所需的单个颜色集合质量界：任意至多含 \(n\) 个颜色的集合 \(S\) 都满足

\[
\sum_{x\in S}\mu(x)
\le\min\left\{\frac{kn}{q},\sqrt{\frac nq}\right\}.
\]

第一个上界由最大权重得到，第二个由有限 Cauchy–Schwarz 和平方和估计得到。

| 新增内容 | Lean 声明 |
|---|---|
| 每个最优颜色权重小于 \(k/q\) | `Palette.optimal_weight_lt_div` |
| 碰撞质量的两项估计 | `Palette.collisionMass_ge_two_moments` |
| rainbow 加权值的碰撞矩上界 | `Palette.weightedValue_le_collision_moments` |
| 完整最优权重矩引理 | `Palette.optimal_weight_moment_bounds` |
| 原稿自然数参数版本 | `Palette.optimal_weight_moment_bounds_nat` |
| 小颜色集质量的两个上界 | `Palette.optimal_subset_weight_le_min` |

矩估计的详细对应与推导见 `OPTIMAL-MOMENTS.zh-CN.md`。第七阶段把这些小颜色集质量界接入了下面的坐标预算引理。

## 第七阶段：坐标预算集中

原稿 `fu-lem:budget` 已由 `CoordinateBudget.exists_heavy_coordinate_of_min` 证明。对任意有限指标类型，设实数 \(b\ge1\)，且

\[
x_i\ge0,\qquad \sum_i x_i\le1,\qquad
0\le s_i\le\min\{b x_i,\sqrt{x_i}\}.
\]

若

\[
\prod_i(1-s_i)\le\kappa<2^{-8b^2},
\]

则存在实际坐标 \(j\)，满足

\[
x_j\ge1-4\kappa.
\]

这里的 \(2^{-8b^2}\) 使用实数幂，系数 \(4\) 与原稿一致。`CoordinateBudget.exists_heavy_coordinate` 提供把线性界和平方根界分别列为假设的接口。定理包含 \(s_i=0\)、\(s_i=1\) 及 \(\kappa=0\)；指标集为空时，空乘积为一，前提本身矛盾。

证明分为两步。先反设所有坐标都满足 \(x_i\le1-1/(2b)\)。平方根界给出

\[
1-s_i\ge\frac1{4b}>0,\qquad
-\log(1-s_i)\le4b^2x_i.
\]

求和并指数化，得到

\[
2^{-8b^2}\le e^{-4b^2}\le\prod_i(1-s_i),
\]

与阈值矛盾。于是某个 \(j\) 满足 \(x_j>1-1/(2b)\)。其余坐标的 \(s_i\) 之和小于 \(1/2\)。再用已证明的有限乘积界 \(1-\sum s_i\le\prod(1-s_i)\)，以及 \(1-\sqrt{x_j}\ge(1-x_j)/2\)，得到

\[
\frac{1-x_j}{4}\le\prod_i(1-s_i)\le\kappa,
\]

从而完成结论。对数只在已经证明每个补质量严格为正的第一步使用，第二步的非严格不等式统一处理零质量和单位质量的情形。

`Palette.exists_coordinate_with_large_optimal_budget` 将这一标量结论应用于实际的最优 palette 权重。设每个有限 rainbow palette \(P_i\) 及其最优权重 \(\mu_i\) 满足上一节的矩估计条件，\(S_i\) 是选定的颜色集合，自然数 \(n_i\) 满足

\[
|S_i|\le n_i,\qquad \sum_i n_i\le q.
\]

令 \(s_i=\sum_{a\in S_i}\mu_i(a)\)。若

\[
\prod_i(1-s_i)\le\kappa<2^{-8k^2},
\]

则某个坐标满足

\[
n_j\ge(1-4\kappa)q.
\]

证明取 \(b=k\)、\(x_i=n_i/q\)，由已经完成的矩估计提供 \(s_i\) 的两个上界。各坐标允许使用不同的有限颜色类型；\(n_i\) 计分配的根数，可以大于不同选定颜色的数量。`Palette.exists_coordinate_with_large_optimal_budget_nat` 给出自然数总预算 \(q\) 的版本。

还计算了实际坐标切片并集

\[
\{t\in\prod_i V_i:\exists i,\ t_i\in S_i\}
\]

在乘积权重下的质量，恰好等于 \(1-\prod_i(1-s_i)\)。并集由 `WeightedKernel.coordinateSliceUnion` 定义，等式由 `WeightedKernel.mass_coordinateSliceUnion` 证明。因此切片并集覆盖至少 \(1-\kappa\) 的质量，就能通过 `Palette.exists_coordinate_with_large_optimal_budget_of_slice_coverage` 及其 `_nat` 版本直接推出同样的根预算集中结论。

| 新增内容 | Lean 声明 |
|---|---|
| 有限乘积与求和的下界 | `CoordinateBudget.one_sub_sum_le_prod_one_sub` |
| 没有重坐标时的乘积下界 | `CoordinateBudget.product_lower_bound_of_no_heavy_coordinate` |
| 已有重坐标时的 \((1-x_j)/4\) 下界 | `CoordinateBudget.heavy_coordinate_product_lower` |
| 完整坐标预算引理 | `CoordinateBudget.exists_heavy_coordinate_of_min` |
| 实际最优权重的根预算集中 | `Palette.exists_coordinate_with_large_optimal_budget` |
| 自然数总预算版本 | `Palette.exists_coordinate_with_large_optimal_budget_nat` |
| 实际坐标切片并集的精确质量 | `WeightedKernel.mass_coordinateSliceUnion` |
| 切片覆盖与补乘积上界的等价关系 | `WeightedKernel.coordinateSliceUnion_mass_ge_iff` |
| 由实际切片覆盖推出根预算集中 | `Palette.exists_coordinate_with_large_optimal_budget_of_slice_coverage` |

详细证明、接口和边界情形见 `COORDINATE-BUDGET.zh-CN.md`。这些结果已在第八阶段接入完整乘积选择命题。

## 第八阶段：完整乘积选择命题

最终入口为 `Palette.exists_rootClass_factor_of_product_hom`，对应原稿 `fu-prop:selector`。设 \(k\ge3\)、\(h\ge k\)，非空禁用族的每个成员都是至多 \(h\) 个颜色的有限 rainbow palette。保留原稿的

\[
c=\binom k2,\qquad A=3k\left(\binom k3+\binom k4\right)+1,
\qquad \gamma=1-c/q+A/q^2.
\]

当 \(q\ge Q(k,h)\)，各有限 rainbow 因子 \(P_i\) 满足 \(\lambda(P_i)>\gamma\)，且环境 palette \(E_i\) 覆盖 \(P_i\) 任意两个不同颜色时，已经证明

\[
\varphi:\prod_i E_i\longrightarrow T\in\mathscr C_q
\quad\Longrightarrow\quad
\exists j:\ P_j\in\mathscr C_q.
\]

Lean 版本允许各因子的颜色类型不同，用同态 \(f_i:P_i\to E_i\) 表示源颜色在环境 palette 中的像；原稿的包含关系是其特例。`SelectorParameters.Q` 逐项使用原稿十项最大值的向上取整，\(K,\eta,m_0,t,a_0\) 和全部系数保持原值。最终入口从 palette 条件构造所需的最优支撑、混合核和精确团分布，不再要求调用者提供这些对象。

证明链已经接通：

1. **兼容关系与根纤维。** 驻点等式控制兼容关系每行的缺失质量，混合核由此构造。兼容颜色可以在共同位置补成允许元组，因此目标根纤维独立；一个坐标上的 pair coverage 则使不同截面交叉独立。
2. **抽样与重根分配。** 各坐标的团分布独立抽样并对齐位置，得到目标根之外的质量小于 \(\eta\)。每个重根分配一个实际重截面，离开所分配切片的质量至多为 \(e=\rho^2/m_0\)。轻根和离片误差给出覆盖率至少 \(1-\kappa\)，其中 \(\kappa<3\eta\)。
3. **预算集中与坏线。** 每个根至多分配给一个坐标。\(n_i\) 统计根，\(S_i\) 统计不同切片颜色，故重复使用同一切片不影响 \(|S_i|\le n_i\)。坐标预算给出某个 \(j\) 接收至少 \((1-4\kappa)q\) 个根，其坏线并集的质量小于 \(1/16\)。
4. **profiles 与完整因子。** 抽出 \(h\) 个完整 cofactor profiles 避开所有坏线。不同源颜色在这些 profiles 上获得的根像集合互不相交，因而至多 \(q\) 个源颜色有非空根像。删去它们后，任一禁用成员的同态都可通过不同 profile 位置映入 \(T-R_T\)，与 deficiency 矛盾。

概率计算的颜色空间是最优权重的正支撑；坏线的两个见证颜色和最后的删除集合都属于**完整的 \(P_j\) 颜色集**。因此结论没有把零权重颜色丢掉。空 cofactor 也包含在证明中；此时空积核恒为一，坏线独立性迫使其为空，单因子情形同样成立。

| 内容 | Lean 声明 |
|---|---|
| 原稿参数与十项界 | `SelectorParameters.Q`、`SelectorParameters.bounds` |
| 由最优支撑构造兼容混合核 | `Palette.exists_compatibilityKernel_on_support` |
| 根纤维独立性 | `WeightedKernel.selectorFiber_independent` |
| 全颜色坏线及其质量界 | `WeightedKernel.selectorBadLines_independent`、`selectorBadLines_mass_le_of_heavy_section` |
| 重根与实际切片的分配 | `WeightedKernel.exists_heavy_slice_assignment` |
| 对齐抽样的根外质量界 | `Palette.data_mass_le_of_complete_marginals` |
| 避开坏集的完整 profiles | `Palette.exists_complete_profiles_avoiding` |
| profiles 推出完整因子的根类性质 | `Palette.rootClass_of_clique_profiles` |
| 具备实际权重输入的乘积选择 | `Palette.exists_rootClass_factor_of_weighted_data` |
| 原稿条件下的最终乘积选择 | `Palette.exists_rootClass_factor_of_product_hom` |

详细假设、参数和证明对应见 [PRODUCT-SELECTOR.zh-CN.md](PRODUCT-SELECTOR.zh-CN.md)。这一命题已在第九阶段接入实际有限目录及乘积障碍。

## 第九阶段：有限目录、guards 与实际乘积障碍

原稿 `fu-sec:catalogue` 和 `fu-eq:product-obstruction` 已经接通。设 \(k\ge3\)、\(h\ge k\)、\(q\ge Q(k,h)\)，禁用族有限且非空，每个成员都是有允许元组、至多 \(h\) 个颜色的有限 rainbow palette。现在实际构造出有限乘积 \(P\)，并证明

\[
P\not\longrightarrow T\qquad(T\in\mathscr C_q),
\qquad
\lambda(Q)>\beta\quad\Longrightarrow\quad P\longrightarrow Q.
\]

general 版本使用 `rootClassCapacity A q`，接收目标 \(Q\) 可以是任意有限 palette。ordinary 版本使用 `ordinaryRootClassCapacity A q`，接收目标要求对称，构造出的乘积同时 rainbow 且对称。两种容量在接口中分别保留。

### 从严格余量到实际有限搜索

`SelectorParameters.guard_gap` 证明了原稿 `fu-eq:guard-gap`：

\[
\Phi_{q,k}(0)-\gamma>\frac{\binom{k}{2}}{q^2}.
\]

证明先把 Bernstein 多项式解释成“不重复根”的概率，用碰撞并事件界得到 \(B_{q,k}(s)\ge1-\binom{k}{2}s^2/q\)，再代入 \(s=1-a_0/q\)。原稿 \(Q(k,h)\) 的数值条件直接控制两个误差项；没有放大 \(Q\) 或修改 \(\gamma\)。这条严格余量同时接到了 general 与 ordinary 根删除类容量。

对 rainbow palette，从实际概率权重独立抽取 \(m\) 次，已经证明精确恒等式及损失界

\[
\mathbb E\Lambda_Q(\widehat\mu)
=\frac{(m)_k}{m^k}\Lambda_Q(\mu)
\ge\Lambda_Q(\mu)-\frac{\binom{k}{2}}m.
\]

取 \(m=q^2\)，严格余量保证某个样本的值大于 \(\gamma\)。它使用至多 \(q^2\) 个颜色，每个权重都写成实际出现次数除以 \(q^2\)，次数之和恰为 \(q^2\)。`HasDenominatorWeight` 把这组有理权重表示为有界自然数计数，并证明该证书经过同态仍保持相同分母。

令 \(N=h\sum_{j=0}^{q}h^j\)。有界诱导障碍与样本颜色的实际并集至多有 \(N+q^2\) 个颜色，仍在根删除类之外，并保留上述证书。`exists_dense_obstruction_catalogue` 把它重标号为 `Fin n` 上的一个实际目录成员，给出到原 palette 的单射同态。只属于障碍、未被抽到的颜色保留为零计数颜色，不会在合并时丢失。

`BaseCatalogue` 直接枚举这些有界颜色类型上的全部 palette。筛选条件为 rainbow、不属于 `RootClass`、存在分母为 \(q^2\) 且值大于 \(\gamma\) 的计数权重，以及 ordinary 情形的对称性。有限族的同态存在性、根删除测试和权重计数均有构造性判定实例；密度筛选比较有理数，不需要判定任意实数 Lagrangian 的大小。

### guards、乘积及普通超图

`PairGuard` 对每个尚未覆盖的**有序**不同颜色对，添加恰好 \(k-2\) 个新颜色和一个允许元组，并用有限类型 `Options` 枚举旧颜色在元组中的全部位置。已覆盖的颜色对不再添加 guards。ordinary 版本在同一颜色集上取完整对称闭包。使用有序对最多使 guard 添加量比无序对方案多一倍；目录基底的 \(N+q^2\) 上界不变。

关键延拓定理从“基底到 pair-covered 目标的单射同态”实际得到某个 guard 到该目标的同态；ordinary 版本再使用目标的对称性。`GuardedCatalogue.Index` 是基底目录与其 guard 选项的实际有限依赖和，`GuardedCatalogue.product` 是所有扩张 palette 的实际有限乘积。颜色类型、选项类型、palette 关系和乘积均有构造性有限枚举。

两个方向的证明分别使用已有工具：

1. **高值目标接收乘积。** rainbow 复制和最小最优支撑给出 pair-covered 的高值近似；有限目录与 guard 延拓产生一个接收因子，乘积投影再给出 \(P\to Q\)。根类容量严格小于一还保证目录索引非空，因而乘积 rainbow。
2. **乘积排斥整个根删除类。** 如果 \(P\to T\in\mathscr C_q\)，完整乘积选择命题会推出某个基底目录成员属于 \(\mathscr C_q\)，与其筛选条件矛盾。

ordinary 乘积经过 `ordinaryGraph` 得到**实际有限简单 \(k\)-图**，保留完整乘积顶点类型及其中可能的孤立点。其 palette 与原 ordinary 乘积严格相等，两个方向均已转成实际 `KGraph.Hom` 命题。

下表中的名称均位于 `SingletonTransfer.Palette.GuardedCatalogue`。

| 内容 | Lean 声明 |
|---|---|
| 高于容量的目标接收某个 guard 因子 | `exists_factor_hom_of_capacity_lt` |
| general 乘积的两个性质 | `general_product_properties` |
| ordinary 对称 rainbow 乘积的两个性质 | `ordinary_product_properties` |
| 实际普通超图 | `ordinaryGraph` |
| 图的 palette 恰为 ordinary 乘积 | `ordinaryGraph_toPalette` |
| 不存在到根类图的图同态 | `ordinaryGraph_not_hom_to_rootClass` |
| 存在到高于 ordinary 容量目标的图同态 | `ordinaryGraph_hom_of_capacity_lt` |
| 同一个图的两个性质合并 | `ordinary_graph_properties` |

这一步完成了有限障碍在 Lagrangian 容量层面的构造和证明。第十阶段把它接到普通 Turán 密度，第十一阶段完成 general palette 的面着色实现。目录部分的详细证明对应见 [catalogue-proof-map-zh.md](catalogue-proof-map-zh.md)。

## 第十阶段：普通密度接口与 ordinary 主定理

原稿 `fu-eq:ordinary-interface` 已由 `OrdinaryDensity.density_eq_ordinaryDeficientCapacity` 证明：

\[
\pi(\mathcal F)
=\sup\{\lambda(G):G\text{ 为有限简单 }k\text{-图，且 }F\not\to G\text{ 对所有 }F\in\mathcal F\}.
\]

其 `_of_bounded` 版本只要求各禁图阶数有共同有限上界，因此包含任意有限禁用族。普通边密度使用 \(|E(G)|/\binom nk\)，均匀 palette 值使用 \(k!|E(G)|/n^k\)；代码证明两者的精确关系，以及至多 \(\binom k2/n\) 的差。

证明两边分别使用实际有限构造：

1. **下界。** 从同态禁图的概率权重独立抽样，得到任意指定大阶数上的实际克隆图。投影保留同态禁性质；精确经验权重公式与密度归一化共同给出所需普通密度。
2. **上界。** 高于容量的宿主密度先产生正比例的高值单射样本。按有限样本图类型分组，得到某个小图的正密度标号副本。有限 Jensen 给出完整 box 概率下界 \(\delta^{L^d}\)，全局位置碰撞概率至多为 \(\binom{dL}{2}/n\)，所以充分大的宿主含有全局注入的完整 box。把每个 transversal 解释为小图嵌入，得到其实际 blowup；禁图到小图的同态再提升为到宿主的嵌入。

复制标签按禁图的全部顶点分配，因此上述提升保留孤立点。完整 box 存在性、同态提升和抽样计数都是已证明的结论。

对第九阶段的实际普通图 \(H_{\rm ord}\)，已经证明它有边，以及其单图同态禁容量恰好等于原 forbidden family 的 ordinary 根删除类容量。令 \(A_F=F.\mathrm{toPalette}\)，最终证明链为

\[
\pi(H_{\rm ord})
=\operatorname{ordinaryRootClassCapacity}(A,q)
=\Phi_{q,k}\bigl(\operatorname{ordinaryDeficientCapacity}(A)\bigr)
=\Phi_{q,k}\bigl(\pi(\mathcal F)\bigr).
\]

`OrdinaryTransfer.graph` 是接受实际 `KGraph` 族的可计算构造。最终入口需要禁用族有限非空、每个成员有边、阶数至多为 \(h\)、\(k\ge3\)、\(q\ge Q(k,h)\)。辅助条件 \(k\le h\) 由这些输入自动推出。参数仍是原稿的 \(Q\)。

阈值本身也已给出自然数算法：`SelectorParameters.computedQ` 通过原参数的整数形式计算十项最大值，`computedQ_eq` 证明它对所有 \(k,h\) 精确等于原 \(Q(k,h)\)。`OrdinaryTransfer.computedThreshold` 从有限输入自动取 \(h=\max\{k,\max_i|V(F_i)|\}\)，再计算这个阈值。相应的 `effectiveGraph`、`density_effectiveGraph_eq` 和 `effective_ordinary_transfer` 自动提供阶数上界，直接接受图族、各成员有边、\(k\ge3\) 和 \(q\) 达到所计算阈值的证明。

此外，`OrdinaryDensity.extremalNumber` 定义实际可达到的最大边数，并证明存在达到最大值的宿主。对所有固定大小的诱导子图双计数，证明归一化极值序列从阶数 \(k\) 开始不增，再证明它收敛到 `OrdinaryDensity.density`。对构造图，这给出

\[
\lim_{n\to\infty}\frac{\operatorname{ex}(n,H_{\rm ord})}{\binom nk}
=\Phi_{q,k}\bigl(\pi(\mathcal F)\bigr).
\]

| 内容 | Lean 声明 |
|---|---|
| 同态禁类容量与普通密度相等 | `OrdinaryDensity.density_eq_ordinaryDeficientCapacity` |
| 有界禁图阶数的更一般接口 | `OrdinaryDensity.density_eq_ordinaryDeficientCapacity_of_bounded` |
| 正密度关系的全局注入 box | `WeightedKernel.exists_dense_box_fintype` |
| 输出单图的同态禁容量等于根类容量 | `Palette.GuardedCatalogue.ordinaryGraph_ordinaryDeficientCapacity_eq` |
| 实际输出普通超图 | `OrdinaryTransfer.graph` |
| ordinary 主密度等式 | `OrdinaryTransfer.density_graph_eq` |
| 含边、密度与结构障碍的总入口 | `OrdinaryTransfer.ordinary_transfer` |
| 原 \(Q\) 的自然数算法及等值证明 | `SelectorParameters.computedQ`、`computedQ_eq` |
| 从有限输入计算阈值与输出图 | `OrdinaryTransfer.computedThreshold`、`effectiveGraph` |
| 自动阈值的完整总入口 | `OrdinaryTransfer.effective_ordinary_transfer` |
| 普通整数极值序列的标准极限 | `OrdinaryDensity.tendsto_extremalNumber_div_choose` |
| 实际输出图的极限形式 | `OrdinaryTransfer.tendsto_extremalNumber_graph` |
| 自动阈值输出图的极限形式 | `OrdinaryTransfer.tendsto_extremalNumber_effectiveGraph` |

详细证明链、归一化与原稿对应见 [phase10-ordinary-density.md](phase10-ordinary-density.md)。

## 第十一阶段：面着色实现

原稿 `fu-lem:face-compiler` 已由 `Palette.exists_face_compiler` 证明。设每个输入禁图都是有边的有限 \(k\)-图，\(A\) 枚举它们在全部顶点顺序下的面 palettes。若有限 palette \(P\) 不能映入任何根删除类成员，则存在实际有限超图 \(H\)，具有 \(P\)-面着色，并满足：

\[
\text{任意 }\rho:\binom{V(H)}{k-1}\longrightarrow[q]\cup\{*\}
\quad\Longrightarrow\quad
\text{某条边重复根标签，或某个输入图有全星边面副本。}
\]

这里的副本使用源图全部顶点上的单射保边映射，包含孤立点。标签定义在全部 \((k-1)\)-面上；从全星副本提取数据着色时，也对不属于源边的面补足颜色。这个颜色由源图的一条实际边提供。

对应的有序结构 Ramsey 定理已在工程内证明：先由 Hales–Jewett 得到局部 partite 引理，再通过自由拼接统一每个底层面的标签，最后应用已证明的有限子集 Ramsey 定理选出保序副本。按原 palette 颜色逐个迭代，得到标签只依赖原颜色的模板副本。完整模板包含每个允许元组，以及每个输入图在每个顺序下的每个 \(P\)-面着色。

根标签判据把这个副本转为上述二分。由二分推出，\(H\) 在**任何顶点顺序**下都不能被任何根类成员面着色。最终结论中的 Ramsey 存在性已经由前面的定理给出。

| 内容 | Lean 声明 |
|---|---|
| 根标签与根类同态的等价判据 | `Palette.exists_rootClass_hom_iff_rootLabelling` |
| 全部顶点顺序的实际 face palettes | `Palette.FaceFamily.palette` |
| 有序部分面着色 Ramsey 定理 | `Ramsey.exists_ordered_face_ramsey` |
| 同时按全部原颜色统一标签 | `Ramsey.exists_canonical_faces` |
| 完整有限模板 | `Palette.FaceTemplate.exists_template` |
| 实际生成图与全标签二分 | `Palette.exists_face_realization` |
| 面着色实现总入口 | `Palette.exists_face_compiler` |
| 任意有限目标颜色类型、任意宿主顺序下的排斥 | `KGraph.not_faceColouring_any_order_of_rootFace_dichotomy` |
| 可执行构造及实际输出着色 | `FinitePalette.faceCompiler`、`faceCompiler_colouring` |
| 可执行构造的完整性质 | `FinitePalette.faceCompiler_properties` |

实现引理使用 \(k\ge2\)，覆盖原稿 \(k\ge3\) 的范围，并包含 \(q=0\)。部分面着色所需的默认颜色由 palette 障碍条件推出。详细证明与可执行搜索见 [phase11-face-compiler.md](phase11-face-compiler.md)。

有效构造使用已有的 `FinitePalette` 编码：从零阶宿主开始，枚举全部面着色并判定全标签二分，找到首个成功阶数后选取编码最小的成功着色。已证明的实现引理给出搜索终止性；最终程序的输入只有有限图族、palette、整数参数及原引理的假设。完整编译器的单边执行例输出两顶点、一条边；加入一个孤立点的输入使底层搜索的最小阶数变成三，直接核验了副本中的全顶点单射条件。

## 第十二阶段：uniform 随机下界与单图容量等式

`TestSystem.domain`、`TestSystem.edgeCount` 和 `KGraph.TestDense` 按实际元组和超边定义坐标测试条件。测试域包含重复元组；边计数严格排除它们。`UniformDensity.density` 采用全部 \((k-2)\)-坐标测试，按每个正误差下任意大的禁图族自由宿主定义。`density_empty_eq_ordinary` 同时证明空测试系统给出的密度等于 ordinary 密度。

随机面着色证明已经闭合：每条实际边的成边概率等于 palette 的权重值，任意测试的期望为该值乘以单射测试元组数，重复元组损失至多 \(\binom{k}{2}n^{k-1}\)。改变一张面最多改变 \(k!n\) 个有序边元组；实际乘积测度上的 McDiarmid 不等式与精确的测试数

\[
2^{\binom{k}{k-2}n^{k-2}}
\]

给出一个同时满足全部测试的着色。生成图的禁图族自由性质通过沿实际副本拉回顶点顺序证明，包含全部孤立点。取上确界后得到

\[
\operatorname{deficientCapacity}(\mathcal A_{\mathcal F})
\le \pi_{\mathcal L_k}(\mathcal F).
\]

另一条证明链将完整 guarded product 可执行地编码为 `FinitePalette`，交给面着色实现定理，得到实际计算定义 `UniformPaletteTransfer.effectiveGraph`。其阈值精确等于

\[
Q\!\left(k,\max_{F\in\mathcal F}\binom{|V(F)|}{k-1}\right).
\]

输出单图 \(H\) 的完整容量满足

\[
\operatorname{deficientCapacity}(\mathcal A_{\{H\}})
=\operatorname{rootClassCapacity}(\mathcal A_{\mathcal F},q)
=\Phi_{q,k}\!\left(\operatorname{deficientCapacity}(\mathcal A_{\mathcal F})\right)
\le\pi_{\mathcal L_k}(H).
\]

前三项的等式及最后的不等式都已证明。把输入与输出的容量同时识别为实际 uniform 密度，还需要 LSWZ Theorem 1.4 中使用的 reduced-hypergraph / regularity 上界。该上界目前没有被形式化，也没有被加入这些定理的假设或公理。

主要入口为 `UniformDensity.deficientCapacity_le_density`、`UniformPaletteTransfer.deficientCapacity_effectiveGraph_eq_phi` 和 `UniformPaletteTransfer.phi_deficientCapacity_le_density_effectiveGraph`。完整证明地图、常数、来源及有限执行例见 [phase12-uniform-density.md](phase12-uniform-density.md)。

## 如何验证

本轮采用**增量源码编译**：复用历史已验证模块前，核对固定工具链、依赖清单、源码及编译文件哈希；新增模块和受影响的入口从源码编译。具体基线及逐模块处理记录保留在验证报告中。最终验证统一核对所有审计目标的定理陈述与公理依赖，并把所有目标及其完整传递依赖导出到空的 Lean 内核中重放。

第六阶段曾把第五阶段的模块全部从源码重新编译，再验证当时的新增模块；历史记录保留在 `verification/restored-phase5-build.json` 和 `verification/baseline-phase5.json`。第六阶段基线及第七阶段环境恢复记录仍在 `verification/baseline-phase6.json` 和 `verification/environment-restoration-phase7.json`。

模块数、目标数、警告数和本轮增量编译数量见 `verification/final-summary.json`；逐模块记录见 `verification/build-results.json`，内核重放结果见 `verification/kernel-replay.json`。第四阶段记录和第三阶段的完整源码重建记录仍分别保留在 `verification/baseline-phase4.json` 和 `verification/baseline-phase3.json`。

工程固定了 Lean 与 mathlib 版本。解压后，安装相应 Lean 工具链，运行：

```sh
lake exe cache get
lake build
lake env lean verification/Axioms.lean
```

还可运行 `scripts/rebuild.py` 从源文件重建所有导出的项目模块；其默认模式不会使用项目先前生成的证明文件。可选的 `--incremental` 模式仅复用哈希、版本和依赖检查均通过的历史已验证模块；新的模块、改动过的模块及其依赖者都会重新编译。`scripts/replay.py` 导出主要定理的声明、证明项及完整传递依赖，再使用 `leanchecker --from-export` 在空的 Lean 内核环境中重放；重放前后都会核对源码、编译文件、依赖清单和公理审计目标是否与成功构建记录一致。这项检查使用 Lean 内核。

`verification` 目录提供构建结果、每个模块的日志、公理依赖输出和源文件哈希。导出定理的公理依赖仅为 Lean/mathlib 的标准 `propext`、`Classical.choice`、`Quot.sound`。工程没有使用 `sorry`、自设未证公理或 `native_decide`。

## 尚未完成的论文内容

- uniform 密度到面着色 deficient 类容量的上界，随后闭合定理 1.1 的 uniform 等式；其随机下界、实际单图构造和容量恒等式已经完成；
- 定理 1.1 的 vertex–pair 分支；
- 定理 1.2 对多个 test systems 与余度的同步有理转移，以及 cherry 分支；
- 多项式变换 Φ 的严格单调性、逆公式、代数次数界与有理阈值命题；
- F_{3,2} 等应用所引用的外部基准密度定理。

后续工程可以直接复用本包的有限超图、嵌入、密度上确界、有限选择、抽样和 Ψ 模块。逐项对应表见 `theorem-map.json`。


## 第十三阶段：任意类大小的 reduced graph 上界

已证明：若 `k ≥ 3`，对有限禁图族的 deficient face-palette 容量 `α` 及任意 `ε > 0`，充分大的 `(α+ε)`-dense reduced graph 必有某个禁图的 reduced embedding。原始面类大小任意，只要求有限且非空。

核心压缩定理首先选择仅依赖 `k,ε` 的类大小 `s`，再对任意目标指标数 `m ≥ k` 选择宿主阈值。原稿需要的参数顺序在 Lean 定理中直接体现。采样允许重复，保留标签计数，并已证明采样与指标限制都保持禁形。

主要入口为 `ReducedGraph.exists_contraction`、`ReducedGraph.eventually_density_le_capacity` 和 `ReducedGraph.eventually_embeds_above_capacity`。详细的证明连接、源文件地图、较宽但合法的抽样预算与剩余接口见 [phase13-reduced-upper.md](phase13-reduced-upper.md)。

实际 uniform 密度尚未与容量证明相等。接下来需要的是超图正则性产生 reduced graph 并提升嵌入的步骤；没有将它加入公理，也没有改变第十二阶段的实际坐标测试密度定义。

## 第十四阶段：clique 密度、能量与实际 polyad 提取

已经证明坐标测试密度到无序 clique 密度的精确转换：有序成边数等于无序成边数的 `k!` 倍，因此误差由 `η` 变为 `η/k!`。定义涵盖 nullary 图与空元组；重复元组不造成额外的转换损失。

相对正则性采用实际集合计数，并具体实现了若干 lower subgraphs 的 clique 集合之并所给出的测试。已证明 regularity `δ` 推出 discrepancy `δ`，而 discrepancy `δ²` 在正误差、非空 ambient 下推出 regularity `δ`。

分划能量部分完成了精确 refinement identity、见证集合的平方增量以及有界次细分。对任意精度 `ε>0`，先选定 `L`，再对任意有限概率空间、`[0,1]` 值函数、初始分划及测试族，构造细分使全部测试偏差至多 `ε`，标签数至多为初始标签数乘以 `2^L`。零质量点与未使用标签均包含在证明中。

实际 polyad fibers 的互斥覆盖和边数聚合也已证明。在逐 constituent 的 balanced counts、测试密度下界和坏 clique 质量界下，`FacePartition.regularReduced_uniformDense_of_loss_budget` 构造 `(d-ε)`-dense reduced graph；五项非负损失之和只需不超过 `ε`。每条入选 reduced edge 对应一个非空、满足指定相对正则性且密度超过阈值的实际 cell。

第十四阶段结束时，后续接口包括兼容的多层正则分划、lower-complex 计数、crossing polyad 与 clique-union 测试的对应，以及 reduced embedding 的宿主提升。第十五阶段已接通测试对应，并证明固定测试数的顶层面分划存在性；其余多层计数与嵌入接口继续保留。

本阶段新增 11 个数学模块、1,682 行 Lean 源码。统一验证涵盖 225 个模块、723 个主要声明、731 项陈述查询、30 个内核例和 3 项执行检查，零警告；全部目标及其传递依赖通过空内核重放。详细证明、参数和模块对应见 [phase14-regularity-foundations.md](phase14-regularity-foundations.md)。


## 第十五阶段：共享面分划与实际宿主的顶层正则性

本阶段证明了一个实际存在结论：固定 `k ≥ 3`、cluster 数 `m`、测试数 `q` 和误差 `δ > 0` 后，可以先选定标签数上界 `t`。随后，对任意有限非空 clusters 和它们之上的任意实际宿主 `G`，存在同一个面分划，使所有面至多有 `t` 个非空类，而且每个 constituent 中不正则 polyads 的真实 clique 总数都小于 `δ` 乘以该 constituent 的完整顶点乘积大小。

证明链现已包括实际无序超图与局部赋值的双向对应、实际 clique-union 测试、压缩未使用标签的共同面细分、带符号的 cell witnesses、`δ⁴` 能量增长、总能量终止及最终大小界。单步细分的大小递推为 `b ↦ b·2^(q·b^k)`；总能量至多为 `choose(m,k)`，因此选择 `L > choose(m,k)/δ⁴` 即可保证终止。取 `b₀=1`、`t=b_L`，这个界在 clusters 和宿主被量化之前已确定。

总入口为 `FacePartition.exists_host_face_regularity_bound_clique_counts`；等价的原有质量接口和归一化版本分别为 `exists_host_face_regularity_bound_counts`、`exists_host_face_regularity_bound`。`faceRegular_iff_cliqueRegular` 已将前一阶段留下的实际 polyad 测试对应接通，测试数、实际密度和误差不变。

加权清理方面，已经从总体坏权重预算推出实际指标子集，并从乘积权重的期望预算同时选出一个真实 transversal 和指标子集。论文应用所需的 lower-complex 计数预算还需继续提供。

接下来的重点是 lower layers 的正则性、近等大的 clique 计数，以及 reduced embedding 到原宿主的提升。当前定理的 `q` 先于输出上界 `t` 固定；完整多层定理所需的 `r(a)`、`δ(a)` 参数函数需要进一步处理。坏 clique 质量小也尚不直接给出坏 profile 数量的比例小，因此 balanced-count 假设继续保留在 reduced extraction 接口中。

本阶段新增 21 个数学模块、2,865 行 Lean 源码；统一构建涵盖 246 个模块，920 项主要声明公理审计与 928 项陈述查询通过，零警告。全部审计目标及其传递依赖通过空内核重放。29 个内核例覆盖 crossing 限制、空或异质 clusters、零测试数、重复测试的实际标签压缩、正负偏差及清理边界。完整证明地图见 [phase15-face-regularity.md](phase15-face-regularity.md)，当前构建与审计统计见 `verification/final-summary.json`。

## 第十六阶段：实际复杂形计数、条件嵌入与输出测试数

本阶段证明了有限向下封闭 partite complex 的实际乘积计数。设 \(N=\prod_i|V_i|\)，\(H\) 是非空面组成的向下封闭约束族，\(M(H)\) 是满足全部关系的真实赋值数。对每个 \(X\in H\)，若其关系在实际 lower domain \(\Omega_X\) 上具有密度参数 \(d_X\in[0,1]\)，并满足误差 \(\delta_X\ge0\) 的相对正则性，则
\[
\left|M(H)-N\prod_{X\in H}d_X\right|
\le \sum_{X\in H}\delta_X|\Omega_X|
                  \prod_{i\notin X}|V_i|
\le N\sum_{X\in H}\delta_X.
\]

这里的切片表示已经证明：固定 \(X\) 外部的顶点后，所有不包含 \(X\) 的其他面条件共同构成一个真实 face test。每次删除一张最大面，既保留向下封闭性，也保留它的所有真子面条件。对切片误差求和并沿此删除顺序归纳，就得到总计数界。最终定理不需要另行假设切片可表示或单步计数成立。

对全部 \(1\) 至 \(s\) 阶面组成的完整复杂形，若单点层完整、各 \(j\)-面使用共同参数 \(d_j,\delta_j\)，令
\[
\rho=\prod_{j=2}^{s}d_j^{\binom mj},
\qquad E=\sum_{j=2}^{s}\binom mj\delta_j.
\]
已证明 \(|M-\rho N|\le EN\)；当 \(E\le\varepsilon\rho\) 时，得到 \((1-\varepsilon)\rho N\le M\le(1+\varepsilon)\rho N\)。每层二项式重数由正式计数证明给出；单点层用精确零 discrepancy 处理。coherent 关系的 lower domains 及其正则性测试已与实际 clique domains、clique-union tests 对应，完整计数入口直接接受这些通常的 clique 正则性条件。

实际嵌入也已接通。若源 clusters 非空、每条源边都属于约束族 \(H\)、源边关系映入宿主边集，并且 \(\sum_X\delta_X<\prod_Xd_X\)，则存在实际单射保边映射。顶点可以按照任意预先给定的单射 cluster 映射落入指定顶点类；所有孤立点都保留在映射定义域中。总入口为 `PartiteComplex.exists_indexed_embedding_of_regular_complex` 及其 discrepancy 版本，正计数由内部计数定理导出。

另一项增强是顶层分划的测试数。现在可以预先给定整个面类大小向量上的任意函数 \(r\)，输出分划 \(P\) 恰好满足测试数 \(r(P.\mathrm{size})\) 所要求的正则性。\(r\) 不必单调。证明使用有限盒上的最大值来控制类数增长，同时保留固定正误差 \(\delta\) 的能量终止论证。统一类数上界仍在所有有限非空 clusters 和实际宿主之前选定。

下一步是构造兼容的多层分划及依赖最终参数的低层误差，并把本阶段计数用于实际清理和 reduced extraction。完整 uniform 上界还需要更强的顶层嵌入，其顶层误差须先于低层密度选择；当前的总误差预算嵌入尚未提供这个参数顺序。完整 uniform 等式继续保留为待完成项。

本阶段新增 17 个数学模块、2,420 行 Lean 源码和 146 个公开声明。统一验证涵盖 263 个模块、1,066 项主要声明公理审计和 1,074 项陈述查询，零警告；全部主要声明及其传递依赖通过空内核重放。本阶段六份检查文件的 32 个内核例全部通过。完整证明、条件与模块对应见 [phase16-complex-counting.md](phase16-complex-counting.md)，当前验证统计见 `verification/final-summary.json`。

## 第十七阶段：多层 profile 的实际计数与共同标签清理

本阶段定义了全部 \(1\) 至 \(s\) 阶面的实际标签函数与完整 profiles。一个面标签连同全部已选下层标签确定实际 cell；由此得到 coherent 关系、真实赋值 fibers 的互斥覆盖和精确计数分拆。限制指标集与计算实际 profile 交换。固定边界后更新本面标签保持 lower domain，各实际 cells 两两不交并覆盖该域。

局部正则性现在只需在非空 lower boundaries 上假设。对面大小作归纳时，先使用已证明的低层 discrepancy 和严格乘积预算得到实际赋值，再由限制证明当前边界非空，最后调用该层局部条件。这样完成边界非空性、实际 profile 计数及实现性，而不用提前假设所有标签组合都能实现。

在 \(m\) 个指标上，profile 数精确为 \(L=\prod_{j=2}^s a_j^{\binom mj}\)。若实际 cell 的目标密度是 \(1/a_j\)、各层满足相应正测试数的 clique 正则性，并且
\[
\sum_{j=2}^{s}\binom mj\delta_j\le\sigma/L,\qquad \sigma<1,
\]
则每个真实 profile fiber 的大小在 \((1-\sigma)N/L\) 与 \((1+\sigma)N/L\) 之间。非空顶点类使它们都非空，实际 assignment-to-profile 映射满射；每个边界上的实际不同非空 cells 恰有相应的 \(a_j\) 个。

这些体积界已用于实际质量转换：坏赋值数至多 \(\eta N\) 时，坏 profile 比例至多 \(\eta/(1-\sigma)\)。若保留正则且实际密度至少为 \(\tau\) 的 profiles，其比例满足
\[
A\ge D-\sigma-\tau-(1+\sigma)\eta/(1-\sigma).
\]
独立均匀面标签在每个指标子集上的限制仍精确均匀，这个边缘分布已从有限乘积平均证明。随后由总体局部坏质量预算选出一套共同标签及一个实际指标子集，使所有保留 constituents 的局部 profile 都非坏且有真实顶点实现。这里的共同选择是面标签，每个 constituent 分别获得局部实现。

原稿的单测试到多测试转换也已证明：\(q\) 个实际测试之并的 discrepancy 至多为 \((2^q-1)\varepsilon|\Omega|\)，从而 \(2^q\varepsilon\le\delta^2\) 在非空 ambient 和 \(\delta>0\) 下给出所需 regularity。明确的正误差函数同时满足有限层计数预算和平方转换预算，不要求给定参数函数单调。

当前后续任务是构造满足这些输出依赖误差的兼容多层分划，将宿主正则性、密度与异常质量统一接入最终 reduced 构造，并完成顶层误差独立于低层密度的更强 embedding lift。完整 uniform 等式仍待闭合。详细证明链及精确条件见 [phase17-profile-cleaning.md](phase17-profile-cleaning.md)。

本阶段新增 15 个数学模块、2,234 行 Lean 源码和 145 个公开声明。统一验证涵盖 278 个模块、37,871 行源码、1,211 项主要声明公理审计和 1,219 项陈述查询，编译零警告。本轮编译 15 个新模块及更新的总入口，另外 262 个数学模块在源码及编译产物哈希核对后复用。全部主要声明及其传递依赖通过空内核重放；六份检查文件中的 35 个内核例全部通过，包括一个面全部为坏时的实际共同标签清理及等簇总坏计数入口。当前统一记录见 `verification/final-summary.json`。

## 第十八阶段：共同细分、两级正则化与实际密度保持

实际多层标签现在具有细分关系、共同细分和精确粗细 fiber 分拆。标签对构成的共同细分保留两套初始标签；对应真实 fibers、局部 cells 和边界是原集合的交。投影在实际实现的细 profiles 上定义，允许未使用标签和空集合。

多颜色共同正则化使用所有颜色和 constituents 的总能量，能量上界为 (c\binom mk)。每次不正则见证增加至少 \(\delta^4\) 的能量，其他项保持不减，最终得到保留任意初始下层面分划的共同细分。输入可为实际超图族，也可为上层实际标签的所有颜色类；后一情形逐 constituent 的总异常计数至多为 \(c\delta N_e\)。

新的两级定理预先接受任意正函数 \(\delta(a)\)、测试数函数 \(r(a,b)\) 及正能量差预算，先于宿主选择共同类数界，再产生粗分划 \(P\) 和细分划 \(Q\)。两者都保留初始下层分划；细分划在误差 \(\delta(P.\mathrm{size})\) 和测试数 \(r(P.\mathrm{size},Q.\mathrm{size})\) 下正则，且总能量差小。外层每次失败支付固定能量预算，内层参数在粗大小向量的有限盒上取界，因此无需参数函数单调。

取总能量差至多为 \(\varepsilon\eta^2\)，已证明所有颜色和 constituents 中密度变化至少 \(\eta\) 的实际赋值比例之和至多为 \(\varepsilon\)。这些异常事件由细 profiles 决定，其体积和与真实赋值数精确相等。

本阶段还给出实际正则近似：保留全部好 polyads 上的上层标签，将其他 polyads 改为一个固定颜色。修改后的每种颜色在每个细 polyad 上都按其实际密度正则，逐 constituent 的修改数至多为 \(c\delta N_e\)。下层初始分划仍被细化保留；上层颜色的非空性和指定密度 \(1/a_j\) 不是该改色操作的结论。

后续要将这些操作组织为具有边界兼容、目标密度、等分和最终输出误差要求的完整多层构造，再完成宿主到 reduced 对象的整合及强嵌入。两级误差目前取自粗分划，完整 uniform 等式仍待闭合。详细条件与模块对应见 [phase18-coarse-fine-regularity.md](phase18-coarse-fine-regularity.md)。

本阶段新增 16 个数学模块、1,933 行 Lean 源码和 127 个公开声明。统一验证涵盖 294 个模块、39,808 行源码、1,338 项主要声明公理审计和 1,346 项陈述查询，编译零警告。本轮编译 16 个新模块及更新的总入口，另有 277 个数学模块在源码及编译产物哈希核对后复用。全部主要声明及其传递依赖通过空内核重放；七份检查文件中的 41 个内核例全部通过，包括实际改色和共同两级正则化的密度保持端点。统一记录见 `verification/final-summary.json`。

## 第十九阶段：实际等分、正则拆分与统一规模下界

本阶段完成了把实际 cell 分成精确等分的正则小块的存在性证明。先独立随机着色，同时控制每个颜色在所有测试上的计数及自身大小；再调整到明确的商余目标，保留全部原有点。若旧块距平均大小至多 \(\eta\)，调整只需改变至多 \(q(\eta+1)\) 个标签，因此每个测试上的总误差至多 \((q+1)\eta+q\)。

实际 face 测试的数量已从其有限见证直接计算。设类大小至多为 \(n\)，测试并数为 \(s\)，其数量至多为 \(2^{s\binom{|I|}{k-1}n^{k-1}}\)。当实际环境满足 \(|\Omega|\ge\rho n^k\) 时，取 \(\eta=\theta|\Omega|\)，尾界的指数为 \(-2\theta^2\rho n^k\)。已经证明一个只依赖固定参数的规模下界，同时控制全部测试和取整损失。

主要端点为 `RandomSplit.exists_equitable_regular_face_split_bound`：先选下界 \(N\)，随后对任意满足大小条件的顶点类、面、\(E\subseteq\Omega\) 和正则性数据，构造实际划分。各块大小精确为 \(\lfloor |E|/q\rfloor\) 或 \(\lceil |E|/q\rceil\)，并且在

\[
(q+2)\theta+\delta/q\le\gamma^2
\]

时，每块都在目标密度 \(d/q\) 处具有误差 \(\gamma\) 的正则性。下界先于实际宿主和 cell 选择；概率成功条件已由证明给出。空源集合包含在结论中，\(q\le|E|\) 保证所有块非空。

同时完成：实际对称差与标签改动的计数界、正则性的目标密度平移、标准切片误差 \(\max\{\delta/\alpha,2\delta\}\)，以及按旧标签分别切出大小恰为 \(h\) 的完整块。后一个构造保留旧标签归属，每个旧纤维的余量精确为其大小模 \(h\)，总余量至多为旧标签数乘以 \(h-1\)。

本阶段新增 **16 个数学模块、1,981 行 Lean 源码、113 个公开声明**。统一验证涵盖 **310 个模块、41,792 行源码、1,451 项主要声明公理审计、1,459 项陈述查询**，编译零警告。本轮编译 16 个新模块及更新的总入口，其余 293 个数学模块经源码与编译产物哈希核对后复用。全部主要声明和传递依赖通过空 Lean 内核重放；五份检查文件中的 **44 个内核例**全部通过，没有 `#eval` 替代证明的情况。源码扫描中证明空缺、自定义公理、`native_decide` 和不安全证明声明均为零。

下一步将单层等分正则拆分、已有共同细分和 profile 计数组装为完整的兼容多层分划，处理指定倒数密度、余项和最终参数处的误差函数。实际宿主到 reduced 对象的整合及强嵌入也继续保留在后续任务中。完整 uniform 等式尚未闭合。详细证明地图见 [phase19-equitable-splitting.md](phase19-equitable-splitting.md)。

## 第二十阶段：完整兼容体系与保留低层标签的扩展

本阶段完成了固定有限参数下完整多层正则等分体系的存在性。预先给定指标数、层数、各层正标签数、正测试数和任意正误差后，存在统一规模下界，使所有足够大的等大小顶点类上都能构造一个实际标签体系。各层相对自己的真实低层边界正则，目标密度是标签数的倒数；每个边界内的 cell 大小精确满足商余等分，全部原有点都被保留。

构造先安排小于所要求误差的内部正误差，使每个秩前缀都满足 profile 计数预算。已有全局计数下界通过消去外部顶点选择的乘数，传到每个非空实际局部边界。随后分别在这些边界上等分，把局部标签函数拼成一个总函数，逐层增加秩。每次扩展精确保留已有的标签函数、关系及低层边界。

主入口是 `ComplexPartition.exists_regular_equitable_hierarchy_bound`。若每个顶点类大小为 \(n\)，完整 profile 数为 \(L_s=\prod_{j=2}^{s}a_j^{\binom mj}\)，则每个 profile 的实际纤维大小介于 \(n^m/(2L_s)\) 和 \(3n^m/(2L_s)\) 之间，且非空。由此，每个兼容边界上确有规定数量的不同非空 cells。这些体积界使用内部小误差证明，最后才将正则性放宽到所要求的误差；所要求的正误差本身无需另满足小预算。

另一个端点 `ComplexPartition.exists_balanced_hierarchy_extension_bound` 从任意给定的合格低秩体系 \(P\) 出发，得到更高秩体系 \(Q\)，满足精确等式 `Q.truncate hrs = P`，同时保留正则性、等分和最终 profile 体积界。此时输入体系只能使用其已有误差，因此保留明确的各前缀计数预算。统一规模下界先于顶点类和给定的 \(P\) 选择。

本阶段新增 **11 个数学模块、1,376 行 Lean 源码、77 个公开声明**。统一验证涵盖 **321 个模块、43,170 行源码、1,528 项主要声明公理审计和 1,536 项陈述查询**，编译零警告。本轮编译 11 个新模块及更新的总入口，其余 309 个数学模块经源码与编译产物哈希核对后复用。五份检查文件中的 **35 个内核例**全部通过；全部主要声明及其传递依赖通过从空环境开始的 Lean 内核重放。源码扫描中证明空缺、自定义公理、`native_decide` 和不安全证明声明均为零。

已完成的构造具有预先规定的有限参数，也能在前缀预算下精确保留给定的低层体系。后续加强正则性定理还需同时处理给定宿主的顶层边集、规定的完整初始分划以及最终输出参数处的误差函数；这需要与已有粗细正则化、密度保持及实际改色结果结合。随后继续完成宿主到最终 reduced 对象的整合及强嵌入，闭合完整 uniform 密度等式。证明链、量词顺序与模块对应见 [phase20-compatible-hierarchies.md](phase20-compatible-hierarchies.md)。

## 第二十一阶段：宿主适配体系、旧颜色细分与并测试放大

本阶段已将宿主正则化的输出写成实际的兼容多层标签体系。对每个 \((k-1)\)-面，先编码所有子面的实际完整 profile，再压缩实际出现的标签。每个面所需标签数至多为 \(\prod_{j=1}^{k-1}a_j^{\binom{k-1}{j}}\)。已有共同面正则化应用于这个编码后，新标签继续确定所有旧标签。把新面标签单射地放入一个共同有限字母表，就得到实际的新体系；其每个已实现局部完整 profile 的纤维恰好等于正则化产生的 polyad。

主要入口 `ComplexPartition.exists_host_hierarchy_regularity_bound` 的复杂度上界先于全部顶点类、完整初始体系和宿主边集族选择。输出细化所有初始标签，并精确保留低于替换层的标签值；每个 constituent 上，落在不正则 polyads 中的实际赋值比例小于规定误差，测试数在实际输出面大小向量处取值。输入体系不需要已有正则性或等分性质，顶点类也不要求等大。真正超图的团并正则性与实际坏团计数版本同时得到。

双尺度入口 `ComplexPartition.exists_two_scale_host_hierarchy_bound` 产生实际粗、细体系 \(C,D\)，满足 \(D\) 细化 \(C\)，\(C\) 细化初始体系；细体系在粗分划实际大小所规定的误差处正则。密度变化至少为 \(\eta\) 的实际赋值比例，对所有颜色与 constituents 求和后至多为 \(\varepsilon\)。这里的坏赋值集合和密度变化集合与面分划版本精确相等，转换不增加误差。

细化边界上的旧颜色也已接通。全局 profile 计数给出新边界的体积比 \(\rho\)，从而旧颜色在新边界上以同一目标密度满足误差 \(\delta/\rho\) 的正则性。一个先于实际边界及旧颜色选择的统一下界，允许分别等分所有“边界、旧颜色”纤维并拼成新标签。新标签精确记住旧颜色，各旧颜色内部具有精确商余大小；相对整个边界，新块大小的误差至多为 \((\delta/q)|\Omega|+1\)，正则目标为 \(1/(aq)\)。

另外，本阶段证明了并测试放大。对实际测试族 \(A_b\subseteq\Omega\)，若所有 \(q\)-并的 discrepancy 至多为 \(\delta|\Omega|\)，则平均有符号 discrepancy 满足

\[
\left|\mathbb E_b\bigl(|E\cap A_b|-d|A_b|\bigr)\right|
\le\frac\delta q|\Omega|+
\frac{q-1}{2}\mathbb E_{b,c}|A_b\cap A_c|.
\]

两两交集平均等于点覆盖概率的平方和，也允许用包含实际测试的另一族集合的二阶矩控制。先选 \(\delta=\varepsilon^2/4\)，再对任意后选 \(\mu>0\) 取 \(q=\lfloor\varepsilon/(2\mu)\rfloor+1\)。当重叠平均至多为 \(2\mu^2|\Omega|\) 时，总平均 discrepancy 至多为 \(\varepsilon\mu|\Omega|\)。这一结论已接入真实面外纤维和 `globalDomain` 的逐面计数；测试可表示性由已有面限制定理直接给出，重叠二阶矩仍是明确的输入。

下一步的计数路线是证明局部单射的类型映射拉回和面外顶点复制所给出的精确双复杂形计数，用已有低层计数推出重叠界，再累积顶层加面误差。加强正则性路线则需允许顶点类细化，将新产生的低层 cells 同时正则化并近似等分，控制标签与环境的改动，并满足最终细体系参数处的误差函数。当前宿主适配体系没有声称其被替换层已经正则等分；完整强嵌入和 uniform 密度等式继续待这些步骤闭合。详细量词及对应声明见 [phase21-host-hierarchies.md](phase21-host-hierarchies.md)。

本阶段新增 **11 个数学模块、1,823 行 Lean 源码和 71 个公开声明**。统一验证覆盖 **332 个模块、44,996 行源码、1,599 项主要声明公理审计和 1,607 项陈述查询**，编译零警告。本轮编译 11 个新模块及更新的总入口，其余 320 个数学模块经源码和编译产物哈希核对后复用。六份检查文件中的 **43 个内核例**全部通过，全部主要声明及其传递依赖通过空环境 Lean 内核重放。证明空缺、自定义公理、`native_decide` 和不安全证明声明均为零；新模块未改变资源限制或关闭 linter。当前统一证据见 `verification/final-summary.json`。

## 第二十二阶段：双复杂形、强计数与重复类型嵌入

本阶段补全了上一阶段的实际重叠输入。对选定面 X，保持 X 上的指标共享，将面外指标复制两份。类型映射在整个双指标集上不必单射，但在每个复制面上单射。已经证明，沿这种映射拉回实际关系时，局部赋值、低层定义域、每个 q-测试和相对密度都精确对应，因此正则参数保持不变。

双复杂形的全局赋值数恰好等于所有面外选择 b,c 所得纤维交集大小之和；对角项 b=c 和孤立坐标均保留。若原低层密度乘积写成 p=αμ，其中 α 是包含在 X 内的密度乘积，则双复杂形的乘积为 αμ²，全体赋值数为 N_X M²。局部计数至少为 (3/4)αN_X，双计数至多为 (5/4)αμ²N_XM²，因此平均交集至多为 (5/3)μ²|Ω_X|，从而满足逐面放大的 2μ²|Ω_X| 预算。

所有这些计数预算可以由一个正的低层误差同时满足：先给低层密度，令 p 为全部低层密度乘积，再选 η=p²/[4(2|L|+1)]。每个双面族至多有 2|L| 个面；各密度至多为一，因此局部及双复杂形的密度乘积均不小于 p²。这个选择先于全部实际顶点类和关系系统。

主入口 `PartiteComplex.exists_top_tolerance_for_strong_counting` 固定有限低层模式 L、顶层模式 T 和 d_min>0，先选择 δ_top>0，随后对任意正的低层密度选 η>0 和共同测试数 Q>0，再接受任意有限非空顶点类、实际关系系统和各自不小于 d_min 的顶层密度。只需低层单测试正则性及顶层 Q-测试正则性，便得到至少一半的完整密度乘积计数及实际满足赋值。公开陈述没有额外重叠或外部计数前提。各顶面的放大预算仍使用各自的 q_e，共同 Q 仅通过重复测试见证提供所需正则性。

`PartiteComplex.exists_top_tolerance_for_shadow_counting` 将这一结论写成原稿的 shadow 公式：低层乘积为 ∏_{j=2}^{k−1} d_j^{|Δ_j(F)|}，顶层下界为 d_min^{e(F)}，体积为全部顶点类大小之积。等大时即 m^{v(F)}。单点关系为完整顶点类，孤立点不产生额外低层约束，也不会从体积中删除。

重复类型的坏赋值数至多为 choose(v(F),2)·m^{v(F)−1}。`PartiteComplex.exists_top_tolerance_for_strong_typed_embedding` 在低层密度之后选择 η、Q 和 N，再对所有 m≥N、实际等大类及任意类型映射 τ 构造真正的 `KGraph.Embedding`，每个源顶点的宿主类精确为 τ 所指定的类。类型映射本身不要求全局单射，空边集和孤立顶点均包括在结论内。

定量入口 `PartiteComplex.exists_top_tolerance_for_strong_typed_counting` 进一步保留至少 (1/4)·d_min^{e(F)}·(∏_{Y∈L} d_Y)·m^{v(F)} 个无碰撞的满足赋值，并构造达到同一下界的实际有限 `KGraph.Embedding` 族。每个嵌入保留规定的类型投影；不同赋值转为不同带标号嵌入，计数精确保持。参数顺序与存在性入口相同。

加强宿主等分正则性与最终 reduced 组装仍是后续工作。当前已经闭合的是从给定实际正则关系体系出发的强计数和嵌入输入；初始体系保留、细化后的低层正则等分及最终输出误差函数，仍需在宿主构造中共同实现。

本阶段新增 **21 个数学模块、2,678 行 Lean 源码和 151 个公开声明**（含一个命名实例）。统一验证覆盖 **353 个模块、47,677 行源码、1,750 项主要声明公理审计和 1,758 项陈述查询**，编译零警告。本轮编译 21 个新模块及更新的总入口，其余 331 个数学模块经源码和编译产物哈希核对后复用。八份检查文件中的 **40 个内核例**全部通过，全部主要声明及其传递依赖通过空环境 Lean 内核重放。证明空缺、自定义公理、`native_decide` 和不安全证明声明均为零；新模块未改变资源限制或关闭 linter。当前统一证据见 `verification/final-summary.json`，详细数学说明见 [phase22-strong-counting.md](phase22-strong-counting.md)。

## 第二十三阶段：实际初始分划、坐标限制与改动预算

实际初始分划现在从宿主顶点集 X、固定 core S 和颜色函数 f 构造。先在 X\S 的每个颜色纤维中调用既有切块定理，再将所有完整块重编号为 Fin t；core 和每种颜色的余项组成实际 exceptional 集 R。每个块大小恰为 h、颜色恒定，不同块和 R 互不相交，且精确满足 th+|R|=|X| 与 |R|≤|S|+|C|(h−1)。各块的实际子类型由 Sigma 嵌入映回原宿主，像恰为保留顶点。

最终选参入口 `exists_initialVertexPartition_parameters_before_divisibility` 固定 t₀、core 大小界 L、颜色数界 b 和正丢弃比例 ρ，先选择 K>0，使 t₀+b+1≤K、b+1≤ρK。随后接受任意 D>0，再取 N₀=2KD+2KL，最后才接受实际宿主、core 和标签。对 N≥N₀，令 h=D⌊N/(KD)⌋，输出 t₀≤t≤2K、D|h、D|th、|R|≤ρN，以及 Kh≤N≤2Kh、L≤h。这个顺序允许正则性输入根据 2K 再返回自己的阶乘整除常数。先前 D 已知的入口继续保留。

`InitialVertexPartition.completeHierarchy` 在这些实际块上赋予每个面唯一标签。所有 actual relations、lower domains 和全局 fibers 均为完整赋值空间；唯一 profile 的体积精确为 h^t。该体系满足 `EquitableCells` 和任意各层正误差下的 `RegularCells`，因此给出原稿完整 crossing 初始 family 的直接构造。

实际坐标嵌入 ιᵢ:Wᵢ↪Vᵢ 将新 relations 和边界精确识别为原集合与子类乘积的交。对于秩至少二的面，每个新 q-测试映成一个旧 q-测试，测试数不增。若新实际边界至少保留 α 比例，则以原目标密度为中心的正则误差为 δ/α；以新实际密度为中心的相应误差为 max{δ/α,2δ}，使用明确的测试与大小前提。`Labeling.vertexPullback` 和 `RegularCells.vertexPullback` 将这些结论传到整个兼容层次，同时保留旧标签和细化关系。

实际面改动的影响通过 cylinder 计数传播。Y 面上一个改动集合 A，在 X⊇Y 上恰有 |A|∏_{i∈X\Y}|Vᵢ| 个扩展。若各面的改动比例为 η_Y，则每个完整 profile fiber 的对称差至多为 (Σ_Yη_Y)∏ᵢ|Vᵢ|；对全部 profiles 求和时，每个改变 profile 的赋值恰好贡献两次。X 的 lower domain 只受选中真子面的标签改动影响，总比例预算记为 B_X，实际边界对称差至多为 B_XN_X。

`regularCells_of_small_label_edits` 使用旧体系的正则性和计数预算证明旧边界正体积，再从实际面标签改动推出新边界体积与新正则性。`exists_uniform_hierarchy_edit_tolerance` 进一步把容差 θ>0 选在所有实际顶点类、P、Q 之前。若 A 是完整 profile 数、ρ=(1−σ)/A，旧误差满足计数预算以及 δ_j<ρε_j²，则 θ 可同时满足 Mθ≤ρ/2 和 δ_j+(M+1)θ≤(ρ−Mθ)ε_j²，其中 M 是选中面数。实际各面改动不超过 θ 后，新体系具有 ε 正则性，每个 profile 仍保留至少 (ρ/2)∏ᵢ|Vᵢ| 个赋值。

顶层使用另一个归一化方式：将边界对称差和关系改动都除以旧实际边界大小。`exists_top_edit_tolerances` 对 0<ε≤1 先选 δ=β=ε²/4，不依赖低层密度或字母表。旧边界体积界 ρ 后给定，再要求实际真子面改动总量 B_X≤βρ，就能保持同目标密度、同测试数的顶层 ε 正则性。正测试数下，新实际密度与旧目标相差至多 ε，转到新实际密度的误差为 2ε。这使顶层误差保持在低层数据之前选择，接上第二十二阶段强计数所需的参数顺序。

| 本阶段主要入口 | 内容 |
|---|---|
| `exists_initialVertexPartition_parameters_before_divisibility` | 块数先于整除常数、宿主之前的实际初始分划 |
| `InitialVertexPartition.completeHierarchy` | 实际块上的完整一标签初始层次 |
| `ComplexPartition.RegularCells.vertexPullback` | 有实际边界体积预算的整个层次限制 |
| `ComplexPartition.lowerDomain_relation_edit_bound` | 实际真子面标签改动到边界对称差的数量界 |
| `ComplexPartition.regularCells_of_small_label_edits` | 从已有正则体系及实际改动得到新正则体系 |
| `ComplexPartition.exists_uniform_hierarchy_edit_tolerance` | 先于所有实际体系的统一正改动容差 |
| `exists_top_edit_tolerances`、`ComplexPartition.regularOn_top_of_label_edits` | 先于低层数据的顶层容差与相对边界改动传递 |

表中名称位于 `SingletonTransfer.Regularity`。这些稳定性结果需要具体构造提供实际小改动；它们没有证明任意宿主吸收层都可被少量改色成正则近等分层。下一步仍要在同一输出中实现宿主适配、低层倒数目标密度与近等分、最终细分参数处的误差函数，再完成最终 reduced 组装。精确商余 `EquitableCells` 是本工程部分构造的较强性质；原稿后续计数只需要相应正则性、近等分体积与非空性。详细数学条件、完整量词顺序和模块对应见 [phase23-vertex-refinement-edits.md](phase23-vertex-refinement-edits.md)。

本阶段新增 **14 个数学模块、2,217 行 Lean 源码、137 个公开声明**。统一验证覆盖 **367 个模块、49,898 行源码、1,887 项主要声明公理审计和 1,895 项陈述查询**，编译零警告。本轮从源码编译全部 14 个新模块及更新的总入口，其余 352 个数学模块经源码和编译产物哈希核对后复用。三份检查文件中的 **12 个内核例**全部通过，全部主要声明及其传递依赖通过空环境 Lean 内核重放。证明空缺、自定义公理、`native_decide` 和不安全证明声明均为零。论文映射的 11 个新增组覆盖全部 137 个公开声明；原 148 组的既有身份、声明和来源引用保持不变，映射共 159 组。最终记录见 `verification/final-summary.json`。

## 第二十四阶段：统一密度的颜色近似与实际加层

本阶段完成了从任意实际密度的正规颜色到统一倒数密度颜色的构造。设实际边界 Ω 大小为 N，旧颜色数为 c。给定新颜色数 M，先构造整数矩阵 w，其行和为实际旧颜色大小，列和为 N/M 的精确商余目标。每行再作指定大小的随机拆分并实际调整标签，拼成新的颜色函数 g。解码函数将新色还原为旧色，错误点数至多为 c(floor(N/M)+1)。

每个旧颜色在 Ω 上以自己的实际密度、误差 δ 正则时，矩阵系数与实际密度的乘积等于 w_ij/N，故新色目标为其精确大小除以 N。将这个目标再改为 1/M，每个测试只增加至多一个点的误差。总正规性预算为

\[
c\bigl((M+1)\theta+\delta\bigr)+\theta\le\gamma^2,
\qquad1\le\theta N.
\]

`RandomSplit.exists_equitable_colour_approximation_regular` 因而给出精确商余大小、统一目标密度 1/M 处的 γ 正则性以及实际解码损失；当 M≤N 时全部新色非空。空旧颜色包含在构造中。

`RandomSplit.exists_divisible_colour_approximation_parameters` 将量词安排成：先按允许损失 ν、新颜色数下界和指定整除常数 D 选 M，使 D|M 且 2c/M≤ν；再接受任意 γ>0，选源误差 δsrc>0 和规模阈值；最后才接受全部实际顶点类、边界和旧颜色。实际边界体积至少为 ρn^k，旧颜色无需各自的正密度下界。新的每个颜色同时具有精确等分、1/M 目标密度处的正规性和非空性，解码损失至多为 ν|Ω|。

`ComplexPartition.exists_regular_equitable_rank_colour_approximation_bound` 已将这个构造写回实际 hierarchy。输入为满足原有计数预算的正规、精确等分低层体系 P，以及在每个真实低层边界上按实际密度达到 δsrc 正规性的源颜色。逐局部 profile 拆分并拼接后，输出 Q 精确保留全部旧标签，满足 Q.truncate=P、RegularCells Q 和 EquitableCells Q。decoder 只依赖当前面的局部低层 profile 和新颜色；每个真实边界内的实际解码损失至多为 2c/a_(r+1) 倍边界体积。源误差与规模阈值在实际 V、P 和源颜色之前选定。

另已定义 `ApproxEquitableCells`，直接记录每个实际 cell 相对其边界的近等分大小，并从倒数目标密度的 `RegularCells` 推出。`BalancedProfiles` 记录完整 profiles 的双边体积。实际面改动预算为 η_Y 时，旧 balance σ 可以传为 σ+LΣη_Y，其中 L 为 profile 数。统一端点 `exists_balanced_hierarchy_edit_tolerance` 先于全部实际体系选共同 θ，随后从旧正规性、旧 counting budget 和实际小改动同时推出新正规性、近等分、(1±σ′)profile 双边体积与非空性，以及每个边界准确 a_j 个非空颜色 cells。输出误差 ε 不需要重新满足 counting budget。

顶点类细化后的父类型关系也已构造。互异父类型的新面精确拉回旧面上的实际关系与低层边界；重复父类型的其他面允许独立补全。若 N 为实际保留顶点总数，B 控制一个父类型中的实际保留顶点数，则有序 k 元组的父类型碰撞数至多为 binom(k,2)(B/N)N^k。实际坏面赋值体积和带有精确的 k! 因子，允许各子类大小不同；共同顶点单射将 B 控制在原父类大小以内。

| 本阶段主要入口 | 内容 |
|---|---|
| `RandomSplit.exists_equitable_colour_approximation_regular` | 任意实际密度的正规旧色近似为统一密度的精确等分新色 |
| `RandomSplit.exists_divisible_colour_approximation_parameters` | M 及整除条件先于任意后给的 γ |
| `ComplexPartition.exists_regular_equitable_rank_colour_approximation_bound` | 精确保留旧低层标签的真实正规等分加层 |
| `ComplexPartition.RegularCells.approxEquitableCells` | 从正规性得到实际近等分 |
| `ComplexPartition.exists_balanced_hierarchy_edit_tolerance` | 实际小改动后同时保留正规性、双边体积和准确非空颜色数 |
| `ComplexPartition.BalancedProfiles.retained_fraction_lower` | 已有 profile balance 直接给出真实 retained 密度 |
| `VertexRefinement.parentCollisionAssignmentMass_le_of_vertexEmbedding` | 从原父类大小控制坏细面实际赋值质量 |

表中名称位于 `SingletonTransfer.Regularity`。完整加强正则性还需要有界的多层近似与正则化循环，将源颜色正则性与同一实际低层边界对齐，并在最终输出参数处满足误差函数。最终 actual host 到 reduced 的组装和完整 uniform 密度等式继续保留为待完成主线。数学说明及精确预算见 [phase24-regular-colour-approximation.md](phase24-regular-colour-approximation.md)；统一编译、公理审计、声明查询和空内核重放的最终统计由 `verification/final-summary.json` 与本阶段报告记录。


## 第二十五阶段：宿主修复、兼容解码和加层后体积控制

本阶段新增实际宿主颜色修复、源误差提前选择、无 profile 数损失的解码累计，以及从局部 decoders 构造统一全局 profile map。所有解码都在实际顶点赋值产生的 profile 处评价；共享子面使用同一局部函数。

新的逐秩计数固定旧低层完整 domain，只加入新秩约束。设新秩面数为 C、新层误差为 γ、新完整 profile 数为 L，则旧 balance 误差 σ 传为 σ+CγL。旧低层当前正则误差没有重新进入计数预算。该结论已经接回实际颜色近似加层，输出继续保有正则性、近等分、完整 profile balance、新层精确大小和解码误差界。

| 主要入口 | 内容 |
|---|---|
| `ComplexPartition.exists_host_colour_repair_with_total_budget` | 任意原颜色的实际正则修复与全体 face 总改色预算 |
| `RandomSplit.exists_source_error_before_test_and_boundary` | 源误差先于测试数、边界体积、秩及指标集 |
| `decoded_label_edit_bound_of_fiber_bounds` | 逐边界错误给出同一比例的全局错误 |
| `ComplexPartition.ofAssignment_decode` | 显式 profile decoder 与实际赋值交换 |
| `ComplexPartition.decoded_comp_error_bound_of_local_decoders` | 两轮损失加实际低层标签改动预算 |
| `ComplexPartition.balancedProfiles_succ_of_regularCells` | 只支付新秩误差的完整 profile balance 传递 |
| `ComplexPartition.exists_balanced_rank_colour_approximation_bound` | 同时保留正则性、近等分、balance及全局解码预算的实际加层 |

名称均位于 `SingletonTransfer.Regularity`。完整宿主适配循环仍需在同一体系上联合产生所有输入，并在最终复杂度处满足误差要求；此处没有宣称完整 uniform 密度等式闭合。完整条件、证明和核验入口见 [phase25-host-repair-and-compatible-iteration.md](phase25-host-repair-and-compatible-iteration.md)。


## 第二十六阶段：修改后细边界上的源正则性与实际修复加层

低层的实际解码错误已控制旧边界与 decoded coarse 边界的对称差，以及 fine 边界流出旧边界的单向质量。新证明始终区分这三者，没有假设 fine 与 coarse 的体积接近。若旧源正规误差为 δ、低层错误为 β、源修改为 μ，新 fine 边界占整个实际面的比例至少为 ρ，则充分预算为 `2(δ+β+μ)≤ρ ε²`，结论直接位于新实际密度处。

统一加层端点现在允许源颜色在另一个旧字母表体系上正规：通过实际局部解码将源正规性传到新的平衡前缀 Q，再构造同一个 R，给出 R.truncate=Q、正规性、近等分、balance、新秩精确商余大小和局部/全局颜色近似。实际宿主修复版本不再把修复源的正规性留作输入，直接由 repair 证明；它将真实修复成本 ν 与拆分错误 2c/M 相加，控制原始源颜色在整个实际面上的解码错误。

真实最终体系的所有中间截断也已接通：从初始 balance σ 出发，秩 t 的误差为 `σ+Σ_{j=r+1}^t binom(|I|,j) δ_j card(Profile I j a)`。一次严格小于 1 的最终预算保证每一步所有完整 profiles 的双边体积与非空性。给定最终字母表后可构造低于任意正上限的新增误差族，旧层误差保持原值。

| 主要入口 | 内容 |
|---|---|
| `RegularOn.edit_ambient_at_density_of_count_budget` | 从精确改动计数得到新实际密度处的正规性 |
| `ComplexPartition.regularOn_colour_on_decoded_relation` | 真实 fine 边界上的过滤颜色正规性 |
| `ComplexPartition.exists_uniform_decoded_rank_extension_bound` | 最终字母表后、旧字母表与全部实际数据前统一选容差并实际加层 |
| `ComplexPartition.exists_repaired_balanced_rank_extension_bound` | 实际宿主修复与同一加层，控制原始颜色全局错误 |
| `ComplexPartition.balancedProfiles_truncations_of_regularCells` | 每个真实中间截断的精确累计 balance 预算 |
| `ComplexPartition.profile_volumes_truncations_of_final_budget` | 一次最终预算供应每层全部 profiles 的正体积 |
| `ComplexPartition.exists_hierarchy_balance_errors` | 最终字母表给定后的正误差族及全部前缀预算 |

表中名称均位于 `SingletonTransfer.Regularity`。有限检查构造三类各四点的实际体系，验证“零解码错误＋旧正规性”仍可在大小为二的新细边界上失败，即使使用该细边界自身的实际密度；失败由合法 `FaceTest 1` 见证。该例明确了 fine 体积条件的作用。

本阶段尚未联合构造输入前缀 Q 与捕获分划 A，并消除最终字母表、源正规化复杂度和最终误差函数的互赖。完整有界循环、actual host 到最终 reduced 的整合、完整 uniform 密度恒等式仍为待完成内容。详细条件与证明对应见 [phase26-decoded-boundaries-and-rank-extension.md](phase26-decoded-boundaries-and-rank-extension.md)。

本阶段新增 **5 个数学模块、903 行 Lean 源码、24 个定理**。统一验证覆盖 **395 个模块、54,621 行源码、2,068 项主要声明公理审计和 2,076 项陈述查询**，编译零警告。本轮从源码编译五个新模块和更新的总入口，复用其余 389 个源码及产物哈希均匹配的数学模块。一个实际层次反例通过内核检查；全部主要声明及其传递依赖通过独立空环境 Lean 内核重放。证明空缺、自定义公理、`native_decide` 和不安全证明声明均为零。最终记录见 `verification/phase26-audit-summary.json`。

## 第二十七阶段：能量稳定的实际重着色与弱细正则性

新增的同名颜色重平衡从真实整数运输量出发。对旧大小 \(m_j\) 与新目标 \(n_j\)，总量相同给出
\[
\sum_j(m_j-n_j)_+=\frac12\sum_j|m_j-n_j|.
\]
随机拆分严格实现这些运输量，因此实际改色成本由这个界支付，随机测试误差仅影响 discrepancy。任意概率目标又可严格舍入到整数大小，总量不变、逐色误差小于 1、零目标保持为空。

实际不交细胞的 discrepancy 现在可以直接相加；将细胞上的目标统一成粗密度后，构造一个真实的全局颜色函数。粗细分划每色能量差不超过 \(\varepsilon_j^2\) 时，其全域真实改色数满足
\[
|\{f\ne g\}|\le\frac{|X|}{2}\sum_j\varepsilon_j+\frac c2|B|.
\]
能量按照实际 \(X\) 的均匀权归一化，不额外乘细标签数；细标签数仅出现在整数舍入项中。

异常细胞版本只在好细胞上要求正则性和浓缩，坏点逐点保持原色。粗胞误差为
\[
K|\Omega_\alpha|+
\#\{\beta\in\mathrm{good}:\mathrm{parent}(\beta)=\alpha\}
+|\{x\in\Omega_\alpha:\mathrm{fine}(x)\notin\mathrm{good}\}|,
\quad K=c(c+1)\theta+c\delta.
\]
最后一项是该粗胞内实际坏点数。若每色不正则细胞的点数至多为 \(\delta n^k\)，细标签数至多 \(L\)，则选择“大且所有颜色正则”的好细胞后，实际坏点质量至多为 \((c\delta+L\rho_f)n^k\)。

统一参数定理先选 \(\delta,\theta,\varepsilon>0\)，再接受 \(L\)，随后选 \(\rho_f>0\)，再接受面测试数和指标类型，最后选类大小阈值。源误差与能量容差均先于细标签界和测试数。统一规模同时吸收整数舍入，并保证每个足够大的细胞具有需要的实际测试浓缩。

两个最终实际端点均位于 `SingletonTransfer.Regularity`：

| 定理 | 结论 |
|---|---|
| `exists_weak_face_colour_rebalance` | 同一 \(g\) 在所有非空粗胞上以旧实际颜色密度达到 \(\gamma\) 正则，实际改色至多 \(\nu n^k\)，坏点保留原色 |
| `exists_weak_face_colour_rebalance_actual` | 另加 \(\gamma\le1\) 和粗胞自身为允许测试后，同一 \(g\) 在新实际密度处达到 \(2\gamma\) 正则，编辑界不变 |

这些端点明确接受等大实际顶点类，从而 \(|X|=n^k\)。好细胞的选择、真实坏点预算、逐细胞浓缩与粗胞 discrepancy 预算均已在证明内部完成。调用者仍须提供实际精确相容的粗细标签、粗胞体积下界、弱细正则性及实际能量差。

既有 two-scale 定理已提供有界弱细分划与小能量差；待完成的是把它们同正体积粗胞、各秩共享的正则近等分 hierarchy、兼容加层与最终完整参数向量处的误差函数联合实现。跨轮改变源颜色后的统一能量迭代也不能直接由本轮固定 \(f\) 的界代替。完整 host-to-reduced 组装及 uniform 密度恒等式仍待这条联合主线闭合。详细条件和证明链见 [phase27-energy-stable-recolouring.md](phase27-energy-stable-recolouring.md)。

### 第二十七阶段最终核验

本阶段新增 **13 个数学模块、2,384 行 Lean 源码、53 个定理和 5 个定义**。统一验证覆盖 **408 个模块、57,020 行源码、2,126 项主要声明公理审计和 2,134 项陈述查询**，编译零警告。本轮从源码编译全部新模块与更新的总入口，复用其余 394 个源码及产物哈希均匹配的数学模块。全部主要声明及其传递依赖通过独立空环境 Lean 内核重放（71.763 秒）；公理依赖仅为允许的 Classical.choice、Quot.sound、propext。证明空缺、自定义公理、native_decide 和不安全证明声明均为零。本阶段未另增有限例检查；验证重点为所有新定理的实际证明与完整依赖重放。最终记录见 verification/phase27-audit-summary.json。

## 第二十八阶段：单秩的联合宿主颜色正则近似

本阶段首先公开固定能量容差，并把原始 family-energy gap 保留到同一组实际层次对象。源误差可以随完整粗尺寸向量变化，而能量阈值只依赖颜色数和允许编辑比例。

小粗胞另作常色修复，编辑数至多为粗标签数乘体积阈值。取
\[
\gamma_0=\min(\gamma/2,1/2),\qquad
\mu=\nu/2,\qquad
\rho=\frac{\nu}{2(H+1)},
\]
先在大粗胞上使用能量重平衡，再使小粗胞常色化。两步共同给出所有粗胞上的新实际密度处正则性，真实改色数不超过 \(\nu n^k\)，无需任何粗胞体积下界。常色修复只改变颜色，不改变粗细分划；它不承诺旧颜色支持或所有原坏点颜色保持。

`ComplexPartition.exists_host_colour_regular_approximation_bound` 已把这些局部步骤接到同一次实际 two-scale 宿主构造。固定初始 hierarchy 字母表、秩、指标数、颜色数、编辑预算、正误差函数 \(\gamma(a)\) 及正测试函数 \(r(a,b)\) 后，先选正源函数 \(\delta(a)\)，再选共同复杂度界 \(T\)，最后在有限参数盒上选类大小阈值 \(N\)。所有实际顶点类、初始 hierarchy 和源颜色族都在这些选择之后量化。

定理输出同一对实际粗细分划 \(P,Q\) 和同一组新颜色函数 \(g\)，同时保证捕获初始 hierarchy、精确 refinement、两组标签数有界、原始颜色的 weak fine badMass 与 raw family-energy gap，以及新颜色在每个粗 polyad 上按新实际密度达到 \(\gamma(P.\mathrm{size})\) 正则。测试数为 \(r(P.\mathrm{size},Q.\mathrm{size})\)，可以任意非单调；每个面的编辑数至多为 \(\nu n^k\)。空粗胞也包含在最终正则性结论中。

最终端点不再要求调用者另外提供粗细分划、粗体积下界、源正则性或能量差。固定的能量阈值为
\[
\left(\frac{\nu}{2(c+1)}\right)^2.
\]
同一 family gap 对原始颜色族逐颜色、逐面供应这一条件；新颜色族没有被宣称继续满足原始能量差。

目前完成的是单个秩、实际粗参数处误差的联合构造。各秩共享且正则近等分、具有 profile balance 的完整 hierarchy，以及最终完整参数向量处的误差安排仍待实现。常色修复没有改变胞的体积，因而不能代替后续真正需要平衡体积的层次构造。完整 uniform 密度恒等式也仍待最终 host-to-reduced 整合。详见 [phase28-joint-host-colour-approximation.md](phase28-joint-host-colour-approximation.md)。

### 第二十八阶段最终核验

本阶段新增 **8 个数学模块、1,232 行 Lean 源码、22 个定理和 1 个定义**。统一验证覆盖 **416 个模块、58,262 行源码、2,149 项主要声明公理审计和 2,157 项陈述查询**，编译零警告。本轮从源码编译全部新模块与总入口，复用 407 个源码及产物哈希匹配的数学模块。全部主要声明及传递依赖通过独立空环境内核重放（72.621 秒）。公理依赖仅为允许的 Classical.choice、Quot.sound、propext；证明空缺、自定义公理、native_decide 和不安全证明声明均为零。本阶段未另增有限例检查。完整核验记录见 verification/phase28-audit-summary.json。

## 第二十九阶段：源变化的能量稳定性与最终配置实际加层

对实际逐面源颜色族，令 `M(f,g)` 为各面真实编辑比例的总和。新定理给出单分划 family energy 的变化至多为 `4M(f,g)`，粗细原始 family gap 的额外损失至多为 `8M(f,g)`；颜色数不再乘在编辑项上。每步允许独立改变源时，旧源增量之和至多为最终新源能量减初始能量，再加 `4ΣM(f_t,f_(t+1))`。给定实际序列后，能量容量与该累计编辑预算供应有限停止判据。

对于只近似解码旧层标签的新 hierarchy，变分能量界给出单关系损失至多为两倍实际解码错误比例。兼容局部 decoder 已接到真实完整 profile：逐面错误预算为 `η_Y` 时付 `2Ση_Y`；有限颜色族的解码项付 `2cΣη_Y`，源改色项单独付四倍实际编辑比例。完整 hierarchy 接口要求顶点类非空，不要求各 profile 胞非空，也不假设精确 refinement 或胞体积下界。

实际重编辑胞通过不交计数控制：阈值 `η>0` 时，总质量至多为编辑比例除以 η。剩余胞中的旧正则性转为新实际密度处的正则性。所有颜色共享同一个重编辑事件，整个异常并集没有额外颜色数的编辑损失。显式尺度 `ε³/(4(ε+1))` 把弱误差 ε/2 稳定为 ε。该结论和能量界已接回同一宿主近似的真实 P,Q,g，新源的损失被明确计入。

最终配置接口接受预先给定的有限 `allowed(s)`，或粗尺寸相关的整个有限参数盒。同一份 P,Q,g 对之后选择的每个允许配置都满足相应误差与测试请求。实际加层版本进一步允许目标完整字母表、各秩误差、测试数和 balance 参数随配置变化；同一 A,B,C,g 支持所有允许配置及其兼容正则平衡前缀 Q，输出真实 R，具有 R.truncate=Q、正则性、近等分、balance、新秩精确大小，以及对原始 f 的逐面 `(ν+2c/b_top)n^(r+1)` 解码界。

| 主要入口 | 已证明的内容 |
|---|---|
| `FacePartition.sum_familyEnergy_gaps_le_colour_edits` | 允许每步改变实际源的累计能量账本 |
| `partitionEnergy_uniform_le_of_approximate_refinement` | 实际 decoder 错误控制近似细化的能量损失 |
| `ComplexPartition.sum_partitionEnergy_decoded_hierarchy_colour_edit_le` | 兼容层次解码及源改色的分项能量预算 |
| `FacePartition.badMass_colour_edit_le_of_cubic_budget` | 源编辑后的显式弱正则性稳定尺度 |
| `ComplexPartition.exists_host_colour_regular_approximation_with_source_stability` | 同一 P,Q,g 的新源能量及弱正则性保证 |
| `ComplexPartition.exists_host_colour_regular_approximation_for_bounded_final_vectors` | 同一宿主近似同时满足整个允许最终向量盒 |
| `ComplexPartition.exists_joint_final_configuration_rank_extension_bound` | 同一 A,B,C,g 支持每个允许最终配置的实际加层 |

名称均位于 `SingletonTransfer.Regularity`。已证明的停止判据接收一个实际序列；加层端点接收一个兼容的正则平衡前缀；最终配置范围也须预先给定。联合构造这些对象仍为主线缺口，不能以增大字母表替代任意最终容差的相容性证明。最低层还要接通顶点 child classes、父类型重复面、chunk 限制及实际碰撞质量。完整 host-to-reduced 组装与 uniform 密度等式尚未闭合。完整论证及量词顺序见 [phase29-source-stability-and-rank-continuation.md](phase29-source-stability-and-rank-continuation.md)。

### 第二十九阶段最终核验

本阶段新增 **11 个数学模块、1,677 行 Lean 源码、46 个定理和 3 个定义**。统一验证覆盖 **427 个模块、59,952 行源码、2,198 项主要声明公理审计和 2,206 项陈述查询**，编译零警告。最终成功构建从源码编译全部新模块与总入口，复用 415 个源码及产物哈希匹配的数学模块。全部主要声明及传递依赖通过独立空环境内核重放（75.323 秒）。公理依赖仅为允许的 Classical.choice、Quot.sound、propext；证明空缺、自定义公理、native_decide 和不安全证明声明均为零。本阶段未另增有限例检查。第一次总入口导入发现的局部实例重名已用唯一显式名称修正，之后重新编译了本轮全部模块；初次记录另存。完整最终核验记录见 verification/phase29-audit-summary.json。

## 第三十阶段：实际顶点基例、父类重复面的全秩补全与有限停止构造

`ParentBlocks.exists_uniform_exact_unary_refinement` 先选 child 数量界，再接受后选整除常数及任意非单调类阶请求。它构造实际等大单色子类、联合单射和真实丢弃预算；对于同一子类上的每个目标字母表 b（b₁=1），实际一元层次给出任意旧一元标签的显式零错误解码。旧字母表不要求一元大小为一。

`Labeling.parentPullback` 在父映射局部单射的面上保留实际旧标签，在碰撞面上给出显式常量 defaults。新证明通过当前 crossing face 的 `profileOnParent` 处理任意 child profile，不假设它是某个旧 profile 的全局提升。真实 boundary-volume 比例 α 传递正则性，误差为 δ/α，测试数和目标倒数密度不变。

全秩补全主定理接受下闭面族上的既有正则标签，在其余面上逐秩实际构造，并保持同一个输出的全局正则性、近等分和 profile balance。每步只支付新增秩的计数误差，精确商余大小仅对新构造的面断言。最终 `exists_parent_hierarchy_completion_bound` 先选内部误差及 child 阶数阈值，再接受实际父子系统和旧层次，在旧 δ·α 正则性及实际 α-volume 条件下完成全部碰撞面，保留所有 crossing labels，精确细化整个旧 pullback，且全部完整 profiles 非空。

一个公共 compatible decoder 现在同时控制各 constituent 的实际 profile 能量。总费用是 `2c·|Face_k(I)|·Ση_Y + 4·colourEditMass(f,g)`；源编辑项不乘颜色数。新的实际状态包含可变化的字母表和源。`exists_uniform_decoded_host_stabilization_bound` 从显式的有限范围单步构造条件出发，真正构造可达停止三元组，逐步扣除损失，不再输入一个现成序列。统一界先于实际顶点类、不变量、步骤规格和初态。

仍须实现与宿主近似相容、同时保持全部正则/近等分/balance/初始捕获条件的有界多秩单步构造。新的停止过程固定指标和顶点系统；本轮补全接受预给字母表及已有 crossing regularity，尚未解决任意最终误差函数和整个输出参数之间的依赖循环。完整 uniform 密度等式尚未闭合。详细参数顺序、证明链及接口见 [phase30-vertex-base-and-hierarchy-completion.md](phase30-vertex-base-and-hierarchy-completion.md)。

### 第三十阶段最终核验

本阶段新增 **16 个数学模块、2,232 行 Lean 源码、80 个定理、17 个定义、1 个结构和 2 个 abbreviation**，共 100 项公开主声明。统一验证覆盖 **443 个模块、62,202 行源码、2,298 项主要声明公理审计和 2,306 项陈述查询**，编译零警告。成功统一构建从源码编译本轮全部新模块与总入口，复用 426 个源码及产物哈希匹配的基线数学模块；所有基线数学源码保持不变。全部主要声明及传递依赖通过独立空环境内核重放（79.172 秒）。公理依赖仅为允许的 Classical.choice、Quot.sound、propext；证明空缺、自定义公理、native_decide 和不安全证明声明均为零。独立只读语义审查覆盖了实际对象、量词顺序、边界情形、解码归一化、损失常数及未完成范围；本阶段未另增有限例检查。完整记录见 verification/phase30-audit-summary.json 和 verification/phase30-semantic-review.json。

## 第三十一阶段：实际二阶宿主近似与统一指标数量阈值

第三十一阶段已从任意初始一元标签及任意 pair-colour host 实际构造同一份二阶层次和 decoder。颜色数 M 先于任意最终正则误差、balance 误差及测试数函数选择；子类数量界先于后选整除常数，阶数阈值先于实际宿主。同一 Q 满足初始一元捕获、正则性、精确商余等分、近等分、全局 profile balance 和全部完整 profiles 非空。真实宿主在保留 child-crossing pairs 上的解码误差为 2E/R²≤ν+n/R；其中父类型碰撞由 n/R 明确支付，旧错误不乘子面数量。同一子类内部的点对不在该计数域中，丢弃顶点的边损失另按原宿主体积计费。完整 selected/collision hierarchy completion 的阈值也已改为只依赖 child 数量界，先于实际 child index type。

更完整的量词、各个实际源、归一化与范围说明见 [本阶段证明地图](phase31-host-rank-two-and-cardinal-uniformity.md)。一般多秩 source/boundary/decoder 联合构造、固定顶点域有损步骤、原宿主 top irregular mass 及完整 uniform 密度等式仍待证明。

### 第三十一阶段最终核验

本阶段新增 **24 个数学模块、3,005 行 Lean 源码、69 个定理和 10 个定义**，共 79 项公开主声明。统一验证覆盖 **467 个模块、65,233 行源码、2,377 项主要声明公理审计和 2,385 项陈述查询**，编译零警告。成功统一构建从源码编译全部新模块与总入口（25 个模块），复用 442 个源码及产物哈希匹配的基线数学模块；基线数学源码全部保持不变。全部主要声明与完整传递依赖通过独立空环境内核重放（75.558 秒）。允许公理仅为 Classical.choice、Quot.sound、propext；证明空缺、自定义公理、native_decide 和不安全声明均为零。所有新模块使用默认 heartbeats 和 -j1；本轮未另增有限例检查。完整验证及独立语义审查见 verification/phase31-audit-summary.json 与 verification/phase31-semantic-review.json。

## 第三十二阶段：固定宿主势函数与实际三阶二择

第三十二阶段已从任意实际三元源出发，构造真实的“扩展或平均能量增量”二择。小增量分支在同一二阶 P 上构造正则源 g，再构造截断恰为 P 的三阶 R，保留正则性、近等分、balance、新层精确大小及原源解码总错误界 (ν+2c/M₃)Fh³；若 P 精确等分，则同一个 R 全层级精确等分。大增量分支返回原源上的实际共同细分 A，平均能量差严格超过 (ν/(c+1))²F，F 为实际三元面数。所有实际三元边界体积由原二阶 balance 推出，分母为 M₂³；源误差先于下层字母表、测试数与索引数量界选定。

同一原宿主上的实际 patch 势函数现有精确恒等式 ΔEhost=k!hᵏ/Noldᵏ·ΔEfamily，像外项严格抵消。结合真实保留量与 crossing triple 数，大分支给出独立于子类数的严格增量 δ²(2/9)(1−ρ)³。固定域实际 patch 状态与有界可达停止已经证明，但高增量细分到下一份正则等分平衡 hierarchy 的几何修复、共同 decoder、累计丢弃及表示不变量仍须构造。另已将二阶解码源延伸到整个原宿主，全部实际改色满足 2E/Nold²≤ν+1/m，且像外保持原色；不宣称例外集合上的正则性。

完整接口、真实计数与尚未闭合的几何迭代见 [本阶段证明地图](phase32-fixed-host-and-rank-three.md)。无条件宿主兼容前缀仍记到二阶；三阶已证明的是实际二择。

### 第三十二阶段最终核验

本阶段新增 **32 个数学模块、3,773 行 Lean 源码、139 个定理、21 个定义和 1 个结构**，共 161 项公开主声明。统一验证覆盖 **499 个模块、69,040 行源码、2,538 项主要声明公理审计和 2,546 项陈述查询**，编译零警告。统一构建从源码编译全部新模块与总入口（33 个模块），复用 466 个源码与产物哈希匹配的基线数学模块；基线数学源码全部不变。全部主要声明及完整传递依赖通过独立空环境内核重放（77.300 秒）。允许公理仅为 Classical.choice、Quot.sound、propext；证明空缺、自定义公理、native_decide 和不安全声明均为零。新模块使用固定 Lean 4.35.0-rc2、固定 mathlib、默认 heartbeats 和 -j1。本轮未另增有限例检查。完整验证及语义审查见 verification/phase32-audit-summary.json 与 verification/phase32-semantic-review.json。

## 第三十三阶段：实际几何修复、固定宿主增量与累计保留量

第三十三阶段已把实际高增量细分 A 修复成下一份二阶正则、精确等分、近等分和平衡层次 Q，同时构造等大 child classes、实际父映射、联合顶点嵌入、pair decoder 及全旧域源 L′。端点允许任意有限有序父指标类型；新字母表 M 先于任意最终误差和测试函数，类数界 U 先于后选整除要求 D，旧类阈值 N 先于所有实际输入。同一个 Q 精确保留初始一元标签，并在任意外部原宿主、像外分区和三元源 H 给出之后仍满足全部能量结论。

实际 raw triple-profile decoder 的错误集合包含于真实 pair 编辑的 cofaces 与父碰撞图之并，错误质量≤3ξ+6/m，因此同一未改动 H 上的能量损失≤6cξ+12c/m。这里 c 是原三元源的颜色数，raw pair 字母表 T 不进入损失；新 Q 对 raw profile 的恢复是近似解码。若 A 捕获旧二阶 P，则实际 old/raw/repaired patch 构成数值 FixedHostState.Step；真实高 gap、保留量和预算条件下，修复后仍有严格 G/2 增量。对给定真实逐轮嵌入链，还已证明丢弃集合不交分解、总丢弃数精确相加及原宿主失边质量界。

第三十四阶段已把这些实际构造接成固定参数的有限三元源迭代。初始几何、真正的低/高分支、前向复杂度界、反向类阶阈值、整除性、初始捕获和累计保留量均已在同一个实际不变量中维护；每个高分支有严格 (ν/(c+1))²/72 增量，统一停止界先于实际输入。最终同一个 S、H′ 满足原宿主编辑质量≤ν、真实遗漏域质量≤3ρ+3/m，以及二者实际并集质量≤ν+3ρ+3/m。完整三阶等分平衡 hierarchy 和最终全向量安排仍待完成，因此 hierarchy 前缀仍记到二阶。

完整定理接口、真实错误集合、量词顺序与未闭合迭代义务见 [本阶段证明地图](phase33-actual-geometric-repair.md)。此前 ordinary 定理 1.1 和直接余度定理 4.25 的完成状态保持不变。

### 第三十三阶段最终核验

本阶段新增 **21 个数学模块、2,556 行 Lean 源码、81 个定理和 16 个定义**，共 97 项公开主声明。统一验证覆盖 **520 个模块、71,619 行源码、2,635 项主要声明公理审计和 2,643 项陈述查询**，编译零警告。统一构建从源码编译全部新模块与总入口（22 个模块），复用 498 个源码与产物哈希匹配的基线数学模块；基线数学源码全部不变。全部主要声明及完整传递依赖通过独立空环境内核重放（76.673 秒）。允许公理仅为 Classical.choice、Quot.sound、propext；证明空缺、自定义公理、native_decide 和不安全声明均为零。新模块使用固定 Lean 4.35.0-rc2、固定 mathlib、默认 heartbeats 和 -j1。本轮未另增有限例检查。完整验证及语义审查见 verification/phase33-audit-summary.json 与 verification/phase33-semantic-review.json。

## 第三十四阶段：真实有限三元源迭代与原宿主总误差

`PairHostGeometry.exists_host_rankThree_regular_approximation` 从任意初始一元标签和三元源出发，内部构造初始二阶几何、每个实际高增量修复和真实的有限停止输出。固定 c、q、η、γ、ν、ρ 后，参数顺序为 m₀、原类数 m≥m₀、统一复杂度 U、任意整除要求 d>0、旧类阶阈值 N，随后才接受实际 n、V、P₀、H。最终输出等大正类阶的实际 S 与原宿主上的 H′；U 先于 d，N 先于所有实际输入。

构造在有限盒内同时控制类数、二阶字母表和像外分区大小，再反向选择未来类阶截断。下一步要求的最小类阶作为请求除数的一部分，实际正类阶与整除性共同保证它。每一步保持最终 d 的整除性，因而提前停止也不会遗漏该输出。取 δ=ν/(c+1)，原宿主能量上界为 c，每个真正的高分支修复后严格增量超过 δ²/72，有限步数上限由此确定。

对任意所求 ρ>0，选择 α=min(1/4,ρ/2) 与 Lε<α，实际累计丢弃账本 α+iε 同时供应半体积保留和最终 ρ 预算。整个迭代保持原始 H；终端才构造 H′，因此原宿主编辑质量≤ν，不乘迭代步数。H′ 在 S 的每个非空三元边界上，按自己的实际密度满足 γ 正则性；在真实跨类像之外逐点等于 H。

实际跨类像具有精确计数 choose(s,k)h^k 和质量 k!choose(s,k)(h/Nhost)^k。由此证明真实未覆盖三元组的质量≤3ρ+3/s≤3ρ+3/m。将它与真实改色集合取并，得到同一个 S、H′ 的完整近似误差≤ν+3ρ+3/m。

本阶段完成固定参数三元源构造。完整兼容三阶 hierarchy 的最终字母表、等分与 balance，最终完整参数向量的一致安排，一般更高秩实际迭代，以及原宿主到最终 reduced 对象和 uniform 密度等式，仍为后续主线。证明细节见 [phase34-actual-source-stabilization.md](phase34-actual-source-stabilization.md)。

### 第三十四阶段最终核验

本阶段新增 **15 个数学模块、1,924 行数学源码、64 个定理、20 个定义和 1 个结构**。统一验证覆盖 **535 个模块、73,560 行生产 Lean 源码、2,720 项主要声明和 2,728 项陈述查询**，全部零警告。

本轮从源码编译全部新模块与总入口，共 16 个模块；其余 519 个数学模块的源码和产物均通过哈希复核，旧数学源码全部未改动。全部主要声明及其传递依赖通过独立空环境内核重放，耗时 125.239 秒，导出闭包为 494,426,870 字节。公理依赖仅为允许的 `Classical.choice`、`Quot.sound` 和 `propext`；源码中的 `sorry`、`admit`、`sorryAx`、自定义 `axiom`、`native_decide`、`unsafe` 计数均为零。固定 Lean 4.35.0-rc2、固定依赖、默认心跳与 `-j1` 均保留。

核验记录为 `verification/phase34-audit-summary.json`、`verification/phase34-semantic-review.json`、`verification/phase34-statement-audit.json` 和 `verification/source-compilation-phase34.json`。独立语义审查覆盖实际对象一致性、量词顺序、早停整除性、真正的有限构造、源不变性、原宿主归一化及遗漏域质量。
