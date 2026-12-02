# finitetosingle 工程续接记录

第四十六阶段的完整核验保存在基线提交 `7737c30f529cc22e046218c3e6b9ebe37d670ebe`。当前 Palomar 版增加了定理 1.1 和 1.2 的独立陈述与证明比较。请从[工程说明](../README.md)进入当前登记文件，或阅读[论文 PDF](forbidden_families-original.pdf)和[逐条覆盖记录](manuscript-coverage.zh-CN.md)。

## 已完成与唯一原文勘误

67 条编号结果逐项覆盖：66 条原陈述已证；6.11 原文字面不成立，已有有限反例和修正版。不能将其写成“67 条原文全部成立”，也不能把已完成的精确参数接口重新列为待办。原 manuscript 原样保存在 `docs/forbidden_families-original.tex`。

本轮已补齐第 4 节有限参数、真实面目录和固定核心计数，第 5 节根扩张／稳定性／诱导平均度扩张，第 6 节原坐标影子关系、计数、任意 r 的有限选择器和任意关系的物理实现。F32 的 `1/3` 数值基准及其直接构造数值示例已无条件证明。

6.11 勘误见 `docs/lemma6-11-erratum.md`：`n=1,T=2,r=1/2` 的形式化反例；`n>0,T≥3` 版本及 `n>0,T≤n` 的全阶数修正版均已证明。后续主定理参数属于已证范围。

## 冻结证据

- 1,630 个模块、177,900 行生产 Lean 源码、8,326 项公理查询、8,338 项陈述查询，零警告。
- 所有公理查询及完整证明依赖经过独立空环境内核重放。
- 仅 `propext`、`Classical.choice`、`Quot.sound`；无证明占位或新增公理。
- `verification/phase46-frozen-sources.json` 保存源哈希；`build-results.json` 保存产物哈希。
- 权威逐条映射为 `docs/theorem-map.json`，历史实现索引为 `docs/theorem-map-through-phase45.json`。

本包的可执行定义及终止性已经验证，不代表实际枚举过巨大输出。新增工作若改变源码，必须重新进行来源核对、编译、公理／陈述查询及空环境重放，再打包。
