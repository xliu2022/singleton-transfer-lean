# 坐标预算集中

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

第七阶段完成原稿 `fu-lem:budget`，并将它接到最优 palette 权重与实际坐标切片的覆盖率上。所有下列 Lean 名称均位于 `SingletonTransfer` 命名空间。

## 1. 原稿的完整结论

设指标集有限，\(b\ge1\)，且

\[
x_i\ge0,\qquad \sum_i x_i\le1,\qquad
0\le s_i\le\min\{b x_i,\sqrt{x_i}\}.
\]

如果

\[
\prod_i(1-s_i)\le\kappa<2^{-8b^2},
\]

则存在一个坐标 \(j\)，满足

\[
\boxed{x_j\ge1-4\kappa.}
\]

这里 \(b\) 和 \(\kappa\) 都是实数，\(2^{-8b^2}\) 使用实数幂。`CoordinateBudget.exists_heavy_coordinate_of_min` 保留原稿的最小值形式；`exists_heavy_coordinate` 将两项上界分别列为假设。

代码允许任意有限指标类型。空指标集的前提会导致矛盾；\(\kappa=0\)、零切片质量和切片质量等于一，都由同一结论处理。

## 2. 没有重坐标时，乘积有统一下界

先假设所有坐标都满足

\[
x_i\le1-\frac1{2b}.
\]

由平方比较得到

\[
s_i\le\sqrt{x_i}\le1-\frac1{4b},
\qquad 1-s_i\ge\frac1{4b}>0.
\]

因此可以对每个因子取对数，并且

\[
-\log(1-s_i)
\le\frac{s_i}{1-s_i}
\le4b\,s_i
\le4b^2x_i.
\]

求和，再使用 \(\sum_i x_i\le1\)，可得

\[
\prod_i(1-s_i)\ge e^{-4b^2}\ge2^{-8b^2}.
\]

最后一个比较只用 \(\log2\ge1/2\)。原稿给出严格比较；形式化使用这个弱比较，已经足以与 \(\prod_i(1-s_i)\le\kappa<2^{-8b^2}\) 矛盾。阈值保持原样。

这部分在 `Weighted/CoordinateBudgetLog.lean` 中完成。对数只用于已经证明所有因子为正的这个分支。

## 3. 从重坐标得到精确的系数 4

于是存在 \(j\)，使

\[
x_j>1-\frac1{2b}.
\]

其他坐标的切片质量满足

\[
\sum_{i\ne j}s_i\le b(1-x_j)<\frac12.
\]

对有限集合直接归纳，证明

\[
\prod_{i\in S}(1-s_i)\ge1-\sum_{i\in S}s_i
\qquad(0\le s_i\le1).
\]

因此，其他坐标的因子乘积至少为 \(1/2\)。另一方面，

\[
1-s_j\ge1-\sqrt{x_j}\ge\frac{1-x_j}{2}.
\]

相乘得到

\[
\prod_i(1-s_i)\ge\frac{1-x_j}{4}.
\]

再与乘积上界比较，便得到 \(x_j\ge1-4\kappa\)。这部分在 `Weighted/CoordinateBudgetBasic.lean` 中完成，总定理在 `Theorems/CoordinateBudget.lean` 中组合两段证明。

## 4. 接到实际的最优 palette 权重

设各坐标的 \(P_i\) 为有限 rainbow \(k\)-ary palettes，允许不同坐标使用不同的有限颜色集。各 \(\mu_i\) 是最优概率权重，并满足上一阶段矩引理的假设：\(k\ge3\)、\(q\ge2c,2A\)、\(\lambda(P_i)>\gamma\)，其中 \(c,A,\gamma\) 与原稿相同。

令 \(n_i\) 为分配给坐标 \(i\) 的根数，\(S_i\) 为对应切片所用的不同颜色。代码保留

\[
|S_i|\le n_i,\qquad \sum_i n_i\le q,
\]

因为多个根可以使用同一切片颜色：它们在 \(n_i\) 中分别计数，颜色在 \(S_i\) 中只出现一次。

上一阶段的矩估计给出

\[
s_i:=\sum_{a\in S_i}\mu_i(a)
\le\min\left\{\frac{k n_i}{q},\sqrt{\frac{n_i}{q}}\right\}.
\]

取 \(b=k\)、\(x_i=n_i/q\)，完整预算引理便给出

\[
\prod_i(1-s_i)\le\kappa<2^{-8k^2}
\quad\Longrightarrow\quad
\boxed{n_j\ge(1-4\kappa)q\text{ 对某个 }j.}
\]

`Palette.exists_coordinate_with_large_optimal_budget` 给出实数 \(q\) 的版本；`_nat` 版本采用自然数根预算，并直接使用原稿中的整数参数不等式。两者都包含零权重颜色。

## 5. 从切片覆盖率直接得到乘积条件

`WeightedKernel.coordinateSliceUnion S` 定义实际的有限元组集合

\[
U=\{t:\text{存在坐标 }i\text{ 使 }t_i\in S_i\}.
\]

在实际乘积权重 \(\mu=\bigotimes_i\mu_i\) 下，已经证明恒等式

\[
\boxed{\mu(U)=1-\prod_i\bigl(1-\mu_i(S_i)\bigr).}
\]

证明先把补集的元组示性函数写成各坐标补集示性函数的乘积，再通过有限乘积求和公式分离各坐标；最后用每个坐标的总权重为一。这里直接计算有限求和，不另行假设独立性公式。

因此实际覆盖率条件 \(\mu(U)\ge1-\kappa\) 等价于所需的乘积上界。最终的 `Palette.exists_coordinate_with_large_optimal_budget_of_slice_coverage` 以及其 `_nat` 版本，将覆盖率、最优权重矩估计和预算集中合并到同一个结论中。

## 6. 主要接口

| 内容 | Lean 声明 |
|---|---|
| 有限乘积下界 | `CoordinateBudget.one_sub_sum_le_prod_one_sub` |
| 没有重坐标时的因子正性 | `CoordinateBudget.no_heavy_section_margin` |
| 两个指数阈值的比较 | `CoordinateBudget.two_rpow_le_exp` |
| 没有重坐标时的乘积下界 | `CoordinateBudget.product_lower_bound_of_no_heavy_coordinate` |
| 已有重坐标时的精确下界 | `CoordinateBudget.heavy_coordinate_product_lower` |
| 完整原稿预算引理 | `CoordinateBudget.exists_heavy_coordinate_of_min` |
| 实际坐标切片覆盖公式 | `WeightedKernel.mass_coordinateSliceUnion` |
| 覆盖率与乘积条件的等价 | `WeightedKernel.coordinateSliceUnion_mass_ge_iff` |
| 最优 palette 的根预算集中 | `Palette.exists_coordinate_with_large_optimal_budget`、`_nat` |
| 直接从实际切片覆盖率出发 | `Palette.exists_coordinate_with_large_optimal_budget_of_slice_coverage`、`_nat` |

## 7. 验证与下一步

第八阶段以 `verification/baseline-phase7.json` 中的已验证模块为基线，对新增模块及受影响的入口进行增量源码编译。所有审计目标统一接受公理检查、陈述核对和空内核重放。当前数量及结果以 `verification/final-summary.json`、`build-results.json` 和 `kernel-replay.json` 为准。

原稿的乘积选择命题 `fu-prop:selector` 已在第八阶段接通。本篇的预算定理现在直接用于重根的实际切片分配；选出的坐标具有足够小的坏线质量，完整 cofactor profiles 随后给出该因子属于根类的结论。证明保留原稿 \(Q(k,h)\) 及零权重源颜色，详见 [PRODUCT-SELECTOR.zh-CN.md](PRODUCT-SELECTOR.zh-CN.md)。下一步是有限目录、守卫构造和 ordinary 密度接口。
