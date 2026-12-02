# 第三十五阶段：一般一致密度的完整转移

## 本阶段闭合的主结论

对非空有限禁图族 F，各成员为有边的有限简单 k-图，k≥3；当 q 达到从有限输入计算出的论文阈值时，实际构造的单图 H 满足

\[\pi_{\mathcal L_k}(H)=\Phi_{q,k}\bigl(\pi_{\mathcal L_k}(F)\bigr).\]

`UniformPaletteTransfer.uniformDensity_effectiveGraph_eq_phi` 是这个等式的最终无条件入口。`effective_uniform_transfer` 同时保留 H 的非空边和根面二分性质。这里的密度通过原始超图的实际坐标测试定义；最终定理不接受正则分划、约化图提取、嵌入提升或密度表征作为外部假设。

## 证明如何连接

1. `hostHierarchyConstruction_allRanks` 从实际二阶基例作归纳，得到所有有限秩的真实、等大、正则、等分和平衡 hierarchy。每个错误/测试函数在实际最终字母表和实际类数处求值。
2. `exists_original_host_rank_source_stabilization` 直接接受原始有限宿主和原始源函数。内部由同一个原始源构造有限能量迭代。统一复杂度界先于任意终端最小类阶和整除要求；最终输出真实嵌入与真实丢弃预算。
3. `OriginalHostProfileDensity` 将完整坐标测试应用于原图，逐个真实低层 profile 得到精确计数。`RankOriginalHostErrorBudget` 用有限复杂度和半数保留把原宿主误差换算为每个实际胞的误差。
4. `RankOriginalSourceRegularity`、`RankOriginalProfileCleaning`、`RankOriginalLowerProfileCleaning` 和 `RankReducedDensity` 用修复源控制原始源的坏胞，准确平均所有局部 profile，选择一个共同低层 profile 和实际指标子集。约化图的边继续来自原始图。
5. `FixedBoundaryReducedEmbedding` 与 `FixedBoundaryReducedFamily` 将真正的约化嵌入提升成原图嵌入，保留孤立顶点。顶层容差先于低层密度选择。
6. `UniformDensity.reducedApproximation` 因而满足此前已证明的有限约化容量上界，给出 `density_eq_deficientCapacity`。将输入族和实际输出单图各应用一次，就得到上述最终 Φ 等式。

## 实际参数与对象

源迭代的增量只依赖固定源颜色数、秩和源编辑预算；字母表增长不会把增量降为零。复杂度同时控制类数、所有活动字母表和像外标签。前向有限盒与反向类阶截断确保真正有限停止，并在提前停止时保留终端整除与最小类阶要求。

每一次修复保留真实父类嵌入，累计丢弃的是原始顶点集合。源修复的真实编辑质量只有一次终端预算，没有迭代次数因子。一般原始面 decoder 读取完整局部 profile；低层标签对源值的影响没有被遗漏。抽取约化图时只用修复源支付坏胞损失，最终嵌入仍进入原始图。

## 验证

统一验证覆盖 **624 个模块、83,949 行生产 Lean 源码、3,113 项主要声明和 3,121 项陈述查询**。本阶段新增89个数学模块、10,298行源码、393个公开声明，其中313个定理。新增源码及总入口全部完成源码编译；其余534个基线数学模块的源码和产物哈希均保持一致。所有编译和陈述查询零警告。全部主要声明及其传递依赖通过独立空环境内核重放，耗时112.623秒，导出闭包517,974,255字节。只使用允许的 `Classical.choice`、`Quot.sound`、`propext`；源码中的 `sorry`、`admit`、`sorryAx`、自定义 `axiom`、`native_decide` 和 `unsafe` 均为零。固定Lean 4.35.0-rc2、固定依赖、默认心跳和 `-j1` 均保留。详见 `verification/phase35-audit-summary.json`、`phase35-semantic-review.json` 和 `source-compilation-phase35.json`。

## 当前仍需完成的全文范围

普通密度分支、上述一般一致密度分支，以及三阶单禁图的直接余度构造已经完成。还需完成顶点—对密度分支、一般阶数同时有限族的有理变换与最小余度、cherry 分支和序列、尚余测试系统归约/零密度情形，以及 Φ 的代数逆、代数次数界和有理阈值。后续正在证明真正的超图删除引理及相关局部修复，工程没有将这些结论作为自定义公理或最终定理假设。

本版本是可独立核验的一致密度完成节点，**不是全文完成声明**。
