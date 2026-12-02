# 第三阶段：完整根删除类、容量和有界诱导障碍

论文：*From forbidden families to single forbidden hypergraphs*  
作者：Heng Li, Xizhi Liu

本阶段把第二阶段的具体根构造与论文中的完整类 \(\mathscr C_q\) 接起来，并证明有限障碍的大小界。这里使用原稿的 deficient、根删除类、\(\alpha\) 和 \(\Phi_{q,k}\)，没有增加论文需要采用的新记号。

## 1. 类的定义与实际结构

`Deficient A P` 表示：禁用族 \(\mathcal A\) 中没有任何成员能同态映入 \(P\)。同态保留允许元组，但可以识别不在同一个元组中的颜色；每个颜色集都包含孤立颜色。

`RootClass A q P` 表示存在一个实际的颜色子集 \(R\)，满足：

- \(|R|\le q\)；
- 任何允许元组都不重复 \(R\) 中的颜色；
- 删去 \(R\) 得到的诱导 palette 是 deficient 的。

对 rainbow palette，第二个条件自动成立。`Rainbow.rootClass_iff` 给出这个简化定义与原定义的等价性。

已经证明 deficient 在同态逆像、诱导子结构、子关系、数据复制和重新标号下保持。根删除类在单射同态逆像、诱导子结构和子关系下保持。根类的逆像结论使用单射，保证被拉回的根集合仍至多有 \(q\) 个颜色。

## 2. 每个根类成员的表示

选定删除集合 \(R\) 后，给这些根分别标上 \(\mathrm{Fin}\,q\) 中不同的标签。其余颜色进入数据部分。因此得到一个明确的单射同态

\[
P\longrightarrow R_q(P-R).
\]

`rootPartitionHom` 定义这个映射；`rootPartitionHom_injective` 证明其单射性。`RootClass.exists_rootExtension_hom` 给出每个根类成员的表示；`rootClass_iff_exists_rootExtension_hom` 还证明逆向蕴含。

这里允许删根后数据颜色集为空。对容量的上界，直接使用包含空数据情形的扩张上界；对下界，先加一个孤立数据颜色，使已有的根构造等式适用。正元数时，增加这个孤立颜色不改变 Lagrangian；只要每个禁用成员都有允许元组，它也不改变 deficiency。

## 3. 完整类的容量等式

容量在所有有限颜色数上取上确界。`FinitePalette` 将有限颜色集等价地重新标号为 \(\mathrm{Fin}\,n\)，因此不会预先限制宿主的大小，也不会漏掉带孤立颜色的宿主。

一般 palette 与普通超图使用各自的数据类：

\[
\alpha=\sup_{P\in\mathscr D}\lambda(P),\qquad
\sup_{T\in\mathscr C_q}\lambda(T)=\Phi_{q,k}(\alpha).
\]

普通情形中，两边的类都限制为对称 rainbow palettes。代码分别定义这两个上确界，防止在一般与普通情形间混用 \(\alpha\)。

| 结论 | Lean 声明 |
|---|---|
| 一般 palette 的完整类容量 | `Palette.rootClassCapacity_eq_phi` |
| 普通超图的完整类容量 | `Palette.ordinaryRootClassCapacity_eq_phi` |
| 每个根类成员的显式表示 | `Palette.RootClass.exists_rootExtension_hom` |
| 表示与类定义等价 | `Palette.rootClass_iff_exists_rootExtension_hom` |
| 增加孤立颜色保持 Lagrangian | `Palette.lagrangian_addIsolated` |

容量等式的假设是 \(q>0\)、\(k>0\)，并且每个禁用成员有至少一个允许元组。等式本身不需要禁用族非空或有限。

上界由上述单射表示、同态下 Lagrangian 的单调性以及根扩张容量公式得到。下界在一般情形使用完整扩张；在普通情形使用只复制数据、保持同样 \(q\) 个根的实际简单超图。已有的 \(k^2/L\) 碰撞误差趋于零，再借助 \(\Phi\) 的连续单调性通过上确界。这一步现在针对整个 \(\mathscr C_q\)，不再局限于指定的构造族。

## 4. 严格小于一的容量

固定一个有限 rainbow 禁用成员 \(J\)，设其允许元组数为 \(m>0\)。对宿主的概率权重 \(w\)，每个源颜色独立取像。由于源元组的颜色互异，任一元组映为允许元组的概率恰为 \(\Lambda_P(w)\)。其余源颜色的权重求和为一，包含孤立颜色。

若 \(P\) 接收不到 \(J\) 的同态，每次颜色赋值至少有一个元组失败。把这一逐赋值的不等式按乘积权重求和，得到

\[
1\le m\bigl(1-\Lambda_P(w)\bigr).
\]

因此

\[
\lambda(P)\le1-\frac1m,
\qquad \alpha\le1-\frac1m<1.
\]

`RandomHom.lean` 证明了完整的有限求和与并事件估计；`ForbiddenGap.lean` 将它提升为两种 deficient 容量的上界。`RootClassGap.lean` 再结合容量等式及已证明的 \(\Phi_{q,k}(a)<1\)，给出 \(q>0\)、\(k\ge2\) 时的 \(\beta<1\)。在每个禁用成员都有允许元组的前提下，只需其中一个成员有限且 rainbow；指标族不要求有限。

## 5. 有界诱导障碍

若每个禁用成员的颜色数至多为 \(h\)，则对任意有限 rainbow palette \(P\)，

\[
P\notin\mathscr C_q
\quad\Longrightarrow\quad
\exists B\subseteq V(P),\quad
|B|\le h\sum_{j=0}^{q}h^j,
\quad P[B]\notin\mathscr C_q.
\]

`Palette.exists_bounded_induced_obstruction` 对实际的诱导 palette 证明这个结论。证明分为两层：

1. 每次删除至多 \(q\) 个颜色后仍非 deficient，于是某个禁用成员的同态像给出至多 \(h\) 个颜色的见证。这里取的是全部颜色的像，而不只是出现在允许元组中的颜色。
2. 在每个见证的颜色上分支，保留深度至多 \(q\) 的见证。有限集合族引理证明所得并集的大小满足 \(b_0=h\)、\(b_{q+1}=h+h b_q\)，并证明这个递推等于 \(h\sum_{j=0}^{q}h^j\)。任意至多 \(q\) 个颜色的删除集合都漏掉其中一个完整见证。

有限集合族部分位于 `Palette/BoundedTransversal.lean`，对 \(h=0\)、\(q=0\) 和空成员也成立。调色板结论不要求禁用索引族有限，只需要每个成员的颜色集有限且有统一大小界。

结合根类对诱导子结构的封闭性，还得到

\[
P\in\mathscr C_q
\iff
\text{每个至多 }h\sum_{j=0}^{q}h^j\text{ 个颜色的诱导子结构属于 }\mathscr C_q.
\]

Lean 声明为 `Palette.rootClass_iff_small_induced`。这是一个数学上的有限判据；当前没有附带枚举全部同态的可执行判定程序。

## 6. 与完整 ordinary 主定理的关系

本阶段完成了原稿 `fu-lem:root-capacity` 的完整类容量内容、其中的严格上界，以及 `fu-sec:catalogue` 开头的有界障碍论证。

第四阶段已经接入最小最优支撑、驻点等式、实际 Hall 运输、混合核和有限乘积独立集界；第五阶段完成重坐标截面引理及精确团边缘分布，包括最优权重版本。相应的单坐标正交投影、高阶收缩、独立坐标和四阶矩、经验分布凸包和循环移位构造也已完成证明，定义直接使用实际权重与有限元组。第六阶段完成 `fu-lem:moments`，包括实际碰撞概率、两项 Bonferroni、最优颜色权重与二阶矩的严格界，以及小颜色集质量界。第七阶段完成 `fu-lem:budget`，保留原稿的实数幂阈值 \(2^{-8b^2}\) 和系数 \(4\)；其最优 palette 权重应用取 \(b=k\)，得到某个坐标承担至少 \((1-4\kappa)q\) 的根预算。这里 \(n_i\) 计算分配的根数，\(S_i\) 收集不同的切片颜色，使用 \(|S_i|\le n_i\) 处理重复颜色。具体范围见 `WEIGHTED-PRODUCT.zh-CN.md`、`HEAVY-SECTIONS-CLIQUES.zh-CN.md`、`OPTIMAL-MOMENTS.zh-CN.md` 和 [COORDINATE-BUDGET.zh-CN.md](COORDINATE-BUDGET.zh-CN.md)。

第八阶段已经把这些引理接成完整的 `fu-prop:selector`，使用原稿的 \(Q(k,h)\)，并在最终根删除结论中保留全部源颜色。兼容核、根纤维、坏线和完整 profiles 的证明链见 [PRODUCT-SELECTOR.zh-CN.md](PRODUCT-SELECTOR.zh-CN.md)。后续还需完成有限目录和守卫构造，再连接普通 Turán 密度与同态禁类 Lagrangian 上确界的接口。已有的余度分支完整结果继续保留。

所有表中声明均处于 `SingletonTransfer` 命名空间。统一验证记录见 `verification/final-summary.json`、`verification/build-results.json` 和 `verification/kernel-replay.json`。
