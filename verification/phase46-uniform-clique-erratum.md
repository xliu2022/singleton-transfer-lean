# Lemma 6.11: an omitted order condition

**Manuscript label:** `fh-lem:dir-uniform-clique`.

The manuscript states that a directed relation of order `n` and minimum
codegree at least `(1-r)n` has a probability distribution on ordered
complete `T`-sets with uniform marginals whenever

\[
6T\binom{T}{3}(r+1/n)<1.
\]

As written, this assertion does not restrict `T`. The proof invokes the
exact clique-marginal theorem at rank three, which requires `T ≥ 3`.
For `T = 0, 1, 2`, completeness is vacuous but an ordered `T`-set still
requires `T` distinct vertices. The displayed numerical inequality does
not impose `T ≤ n` in these cases.

## Formal counterexample

Take the empty rainbow ternary relation on `Fin 1`, with `n = 1`,
`T = 2`, and `r = 1/2`.

* Under the directed-codegree definition used in the project, the degree
  condition tests distinct pairs in each of the three positions. There
  are no such pairs on a one-element set, so the condition is true.
* Since `binom(2,3) = 0`, the displayed numerical left side is zero.
* There is no injection `Fin 2 → Fin 1`. Therefore no probability law
  supported on ordered complete two-element sets can exist, even before
  imposing uniform marginals.

The Lean statement is
`Palette.uniform_complete_marginals_missing_order_counterexample` in
`SingletonTransfer/Palette/DirectedCliqueMarginalsSmallOrders.lean`.
It includes the rainbow property, the actual directed-codegree condition,
the numerical inequality, and the nonexistence of the required law.

## Correct formulations

A correction matching the original proof is to assume **`n > 0` and
`T ≥ 3`**. The positive host order is also a hypothesis of the exact
clique-marginal theorem; adding only `T ≥ 3` does not cover an empty host.
These are the order assumptions of the previously verified theorem
`Palette.exists_directed_complete_marginals` in
`SingletonTransfer/Palette/DirectedCliqueMarginals.lean`.

A formulation covering every nonnegative target order is to assume
**`n > 0` and `T ≤ n`**, together with the original degree and numerical
conditions. The new theorem
`Palette.exists_directed_complete_marginals_bounded_order` proves this
version. It uses the original argument when `T ≥ 3`; for `T < 3`,
`Palette.exists_small_complete_marginals` explicitly pushes the uniform
distribution on injections to the space of ordered tuples. Permuting the
host vertices gives exactly uniform single-position marginals.

## Effect on the main argument

The manuscript's directed product argument sets
`T = ceil(h/eta) + 1`, with `h ≥ 3` and `eta = 2^(-20)/h`, so it uses
`T ≥ 3` and positive host order. Its invocation is already in the proved
range. The missing
condition affects the unrestricted wording of Lemma 6.11; it does not
invalidate that main application.

The original manuscript file has not been changed. This correction and
its counterexample are kept explicit in separate formal statements.
