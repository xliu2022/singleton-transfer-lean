# 第四十六阶段：原稿逐条闭合与 F32 无条件密度

本页记载第四十六阶段的原始核验。Palomar 版的五条登记陈述对应论文定理 1.1 和 1.2。推论 1.3 的证明保存在原工程中。参见[当前工程说明](../README.md)和[论文 PDF](forbidden_families-original.pdf)。

## 完成范围

原稿的 **67 条编号结论均已逐条核对**：66 条按原陈述给出证明；第 6.11 条的原文遗漏必要的阶数条件，已给出有限反例和补充条件后的完整证明。不能把这项记作原文已证。完整对应见 [manuscript-coverage.zh-CN.md](manuscript-coverage.zh-CN.md)，机器可读权威索引为 `theorem-map.json`。

本轮新增 **85 个数学模块、10,411 行源码、483 项公开声明**。第四十五阶段的 1,544 个数学模块保持原样。旧 README、进度和实现索引分别保存在名称含 `through-phase45` 的文件；其中的待办仅代表历史版本。

## 本轮补齐的证明

### 第 4 节：精确有限条件与真实面目录

完成随机单射的精确平方根界、双截面补边、独立集质量与重截面常数。根集中与面乘积选择器直接使用原稿的有限阶数条件，零核心／单核心的取值域保留。彩色类型实现和目录允许不同大小的字母表、不同的实际辅助阶数；有实数阈值的有限列表通过证明相等的有理截断编码。固定核心的抽样及正密度计数保留原稿阶数和计数常数。

主要入口：`KGraph.manuscript_root_concentration_finite`、`SingleCoreAxis.higher_face_product_selector_finite`、`CoreAxis.exists_coloured_universal_product_compiler`、`SingleCoreAxis.computedRealizationProduct_spec`。详细量词及其它入口见覆盖表。

### 第 5 节：原稿定量根标签、稳定性与诱导扩张

根标签扩张采用原式 `S=qp+choose(q,2)`、`K=qp+q²`、`J=p+q(K+1)+1`、`N*=S+hJ+3K+3`。稳定性采用 `z0=rho⁴/(256q)`、`epsilon0=(z0/16)²`，输出真实颜色块及包含于诱导关系的 deficient 子关系，并保留 `36q²rho` 与 `27q³rho` 的误差界。

加权乘积定理对原始、可以非 rainbow 的因子成立；度保持扩张仅假设平均 coordinate degree，输出包含指定颜色的真实诱导 palette，正整数权重具有统一可计算分母。第 5.8 条只固定某个可计算统一界，现有端点满足这一陈述；没有把原证明中一种特定界误写为命题唯一要求。

### 第 6 节：实际影子、原坐标与有限计数

原稿关联次序 `(ij,ik,jk)` 与工程内部删除次序 `(jk,ik,ij)` 之间给出真实面映射、双向单射、计数相等和密度／根分区等价。第 6.3 条使用实际影子大小，而非所有环境点对；各有限图的孤立顶点保留。第 6.4 条仅需给定有序目标列表的正计数种子。

有向乘积选择器保留任意满足原条件的 `r` 及原有限阶数条件。第 6.14 条对任意给定有向关系构造真实有限图，不增加 `q` 的阈值；构造是普通 `def`，并证明终止及正确性。最终图的原稿关联 palette 直接映入输入关系。

### F32 数值基准及直接构造示例

`F32.f32_density` 无条件证明实际五点四边图 `012,013,014,234` 的最小余度密度为 `1/3`。上界通过真实单星、双星、六点双团和有限加权计数得到；所有局部计数也覆盖辅助图内部的宿主顶点。有限族同态比较经过已证的 blow-up 强迫出现，不把同态当作单射。

下界是把顶点分成三类的实际循环构造，边型 `AAB,BBC,CCA`，有 `3m` 个顶点、最小余度至少 `m−2`。上下界使用同一个密度定义。`Direct.f32_family_density_unconditional` 与 `Direct.f32_first_unconditional` 因此无须旧 `h32` 前提，得到相应有理密度序列以及 **135 个顶点、233 条边、密度 3/5** 的第一个实例。

## 第 6.11 条的明确勘误

取空的三元关系，`n=1,T=2,r=1/2`。关于不同输入对的最小余度条件真空成立，`choose(2,3)=0` 使原数值条件成立；但不存在 `Fin 2` 到 `Fin 1` 的单射，也就不存在所需的完整二元组概率分布。

新增 `Palette.uniform_complete_marginals_missing_order_counterexample` 形式化这一反例。保留原证明适用的 `n>0,T≥3` 版本，另由 `Palette.exists_directed_complete_marginals_bounded_order` 证明 `n>0,T≤n` 下的所有非负目标阶数；小阶数由单射上的真实均匀分布处理。后续主定理所用的阶数均在已证范围内。原稿未修改，单独说明见 [lemma6-11-erratum.md](lemma6-11-erratum.md)。

## 验证证据与边界

统一核验覆盖 **1,630 个模块、177,900 行生产 Lean 源码、8,326 项公理查询、8,338 项陈述查询**，所有模块和陈述查询均零警告。本轮统一运行从源码重编 86 个模块，另有 1544 个旧产物经过哈希核对后复用；补充覆盖表中的旧声明审计目标并清除一处未使用类型参数的警告后，最终运行重编 4 个受影响模块，对 1626 个未变产物再次核对工具链、依赖、源码与产物哈希。全部 8,326 项公理查询重跑；其完整传递依赖从空 Lean 环境独立重放，耗时 232.531 秒，导出 732,570,472 字节。

另以编译器的可计算性元数据检查 28 个实际有限构造入口，全部通过；这项检查不实际展开巨大输出。

只依赖 `propext`、`Classical.choice`、`Quot.sound`。生产源码的 `sorry`、`admit`、`sorryAx`、新增 `axiom`、`native_decide`、`unsafe` 数量均为零。没有放松验证门槛。

当前记录包括 `verification/phase46-audit-summary.json`、`verification/build-results.json`、`verification/kernel-replay.json`、`verification/phase46-statement-audit.json`、`verification/phase46-frozen-sources.json` 及独立语义审查记录。

有限构造的程序及其终止性已核验；没有实际展开天文规模的最终单禁图，也不声称具有可用的运行时间界。本结论针对稿件的编号结果及明确列出的数值基准，不等于把参考文献中每个外部定理都重新形式化。
