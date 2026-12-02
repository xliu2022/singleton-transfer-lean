# F₃,₂ 最小余度数值种子的范围与后续接口

本记录为有边界的只读调查，不新增生产证明。它区分已完成的通用转移结论与原稿引用的独立数值种子。

## 当前结论

`CodegreeDensity.density Direct.f32 = 1 / 3` 尚未在本工程中证明。它不是普通 Turán 密度，也不是樱桃密度；本轮证明的 K₅³ 樱桃密度等于 `1/3` 不能替代它。

`SingletonTransfer/Constructions/DirectExamples.lean` 中的 `Direct.f32` 是实际五点三图，零基标号的边为 `{0,1,2}`、`{0,1,3}`、`{0,1,4}`、`{2,3,4}`。该文件无条件证明 `D₁(F₃,₂)` 的顶点数为 135、边数为 233。

`SingletonTransfer/Theorems/Examples.lean` 中的两个数值应用显式接受同一个前提：

```lean
h32 : CodegreeDensity.density Direct.f32 = 1 / 3
```

- `Direct.f32_family_density h32 q` 得到 `D_q(F₃,₂)` 的密度 `(2q+1)/(2q+3)`。
- `Direct.f32_first h32` 得到首项密度 `3/5`，并同时报告已无条件核验的 135/233 计数。

这一前提没有被声明成公理。通用的 `Direct.direct_codegree_transfer` 和 `Direct.direct_codegree_limit` 本身不需要数值种子前提。

## 原始来源

原稿参考文献 `fc-F32`：V. Falgas-Ravry, E. Marchant, O. Pikhurko, E. R. Vaughan, *The codegree threshold for 3-graphs with independent neighbourhoods*, arXiv:1307.0075v3, Theorem 1。

- 固定版本：https://arxiv.org/abs/1307.0075v3
- 正文：https://arxiv.org/html/1307.0075v3
- PDF：https://arxiv.org/pdf/1307.0075

Theorem 1 断言最小余度密度 `γ(F₃,₂)=1/3`。§2 给出纯组合证明；§3 给出旗代数证明。纯组合路线使用加权扩张引理 4、条件密度分解引理 7、blow-up 不变性引理 8，以及双中心星 `S'_k` 和 `K₄(2)` 的引理 9–12，最终利用 `k/(3k−1) → 1/3`。下界来自边型为 `AAB`、`BBC`、`CCA` 的平衡循环三部构造。为消除当前 `h32`，不必形式化后续稳定性及精确有限极值分类。

## 已有可复用基础

| 已有接口 | 作用与边界 |
| --- | --- |
| `CodegreeDensity.density_le_of_eventually_embeds` | 把充分大宿主中的实际嵌入强迫转成最小余度密度上界。 |
| `CodegreeDensity.realizable`、`CodegreeDensity.le_density` | 接入实际禁止 F₃,₂ 的下界构造。 |
| `CodegreeDensity.tendsto_extremalNumber_div` | 连接标准整数极值余度极限；无需重证一般极限存在。 |
| `TestDensity.density_blowup_eq` | 提供一般测试密度的 blow-up 不变性。 |
| `GeneralCodegreeDensity.density_eq_fullBlock` | 将上项专门化到一般最小余度密度。 |
| `ThreeGraph.toKGraph` | 连接早期 `Direct.f32` 表示与一般阶数基础；嵌入、邻域及最小余度定义相容仍需明确适配。 |

这些接口能够承担基础理论和最终拼接，不能单独推出 F₃,₂ 的数值上界。本次源码检索未找到 F₃,₂ 专门的加权扩张、星形增长或循环三部下界实现。

## 建议的后续纯组合证明路线

1. 补齐 `ThreeGraph` 与 `KGraph 3` 的嵌入、余度和密度相容接口，或者将专门组合证明直接写在 `ThreeGraph` 上。
2. 构造实际循环三部图，证明其 F₃,₂-free 性质，并逐类计算点对余度，得到渐近下界。
3. 形式化加权单点扩张、F₃,₂ 局部嵌入分析、双中心星增长及有限迭代，得到上界。
4. 用现有密度接口拼出无条件 `density f32 = 1/3`，再应用已有数值例子定理。

上界可以采用如下接口形状：

```lean
∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ G : ThreeGraph (Fin n),
  G.HasMinCodegree ((1 / 3 + ε) * n) →
  Nonempty (ThreeGraph.Embedding Direct.f32 G)
```

这是后续 API 建议，不是已经证明的新声明。有限宿主版本可减少重新建立条件余度密度极限理论的工作。表示适配属于小范围工作，下界属于独立构造工作；主要实质工作是上界组合引理链。因此应将其列为独立证明阶段，而非本轮接口收尾。

## 计算证书替代路线

论文 §3 附有超过 2 MB 的 `F32Codegree.js`，涉及 426 个六点允许图、旗计数和有理半正定矩阵分解。本工程未发现可直接接入该证书的已证明检查器。采用此路线还需证明枚举完备性、带根诱导计数恒等式、误差控制与有理矩阵证书的正确性。外部脚本检查成功不能直接消除 Lean 中的 `h32`。

基于现有工程接口，纯组合路线更适合作为后续任务。这是工程工作量判断，不是对未经实现的证明给出完成保证。

## 建议的交付范围表述

主转移定理和 K₅³ 樱桃数值序列已经闭合。F₃,₂ 最小余度密度 `1/3` 是原稿引用的另一项独立基准，当前对应数值例子显式以它为前提。工程已有通用桥接基础，尚未形式化该基准的专门组合证明。
