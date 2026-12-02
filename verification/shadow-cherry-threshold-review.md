# Exact shadow threshold for the effective cherry transfer

## Scope and result

The manuscript theorem `fh-thm:cherry-transfer` uses

\[
h_* = \max_i |\partial F_i|,
\qquad q \ge 2^{100} h_*^8.
\]

The older `CherryTransfer` endpoints bound the number of all ambient pairs,
including pairs outside every edge. The new `ShadowCherryTransfer` endpoints
prove and implement the manuscript's actual shadow threshold. No old endpoint
or production file was replaced.

Production files added, now frozen:

1. `SingletonTransfer/Constructions/SupportedJoinBlowup.lean` — 88 lines.
2. `SingletonTransfer/Palette/ShadowFaceFamily.lean` — 194 lines.
3. `SingletonTransfer/Theorems/EffectiveShadowCherryTransfer.lean` — 191 lines.

All three latest source files compiled successfully with exit code 0 and no
warnings using the recovered Lean 4.35.0-rc2 environment. Total: 473 source lines.

## Exact external interface

`KGraph.edgeShadow F d` is the computable finite union of `e.powersetCard d`
over the actual edges `e` of `F`. Its membership theorem is exactly

```lean
s ∈ F.edgeShadow d ↔ s.card = d ∧ ∃ e ∈ F.edges, s ⊆ e
```

The executable threshold is defined by

```lean
ShadowCherryTransfer.shadowBound F :=
  Finset.univ.sup (fun i => ((F i).edgeShadow 2).card)

ShadowCherryTransfer.computedThreshold F :=
  2 ^ 100 * ShadowCherryTransfer.shadowBound F ^ 8
```

`ShadowCherryTransfer.computedOrder` and `computedGraph` are ordinary computable
definitions on finitely encoded input families. Their specification,
`computedGraph_spec`, returns a genuine finite three-graph `H` with a nonempty
edge set, the required cherry-density identity, and both the full and ordinary
pair-root dichotomies for the original input family.

`ShadowCherryTransfer.cherry_transfer` provides the corresponding existence
theorem without `Encodable` assumptions. The more general
`exists_cherry_transfer` accepts any bound `h` on the actual shadow sizes and
the original numerical hypothesis `2 ^ 100 * h ^ 8 ≤ q`.

## Why the reduction preserves the intended semantics

The ordered family retains exactly `FaceFamily.Index F`. In particular, it
still enumerates every bijection from each complete original vertex type to
its finite ordered model. No original vertex, isolated or otherwise, is
deleted from the inputs.

Only the intermediate palette colours are restricted. The proofs
`facePalette_support_image`, `card_facePalette_support`, and
`ShadowFaceFamily.card_color` identify them with the actual lower shadow and
show that their cardinality is invariant under relabelling. Every original
edge tuple is retained. The two palettes have homomorphisms in both directions;
`DirectedDensity.density_le_of_homs` then proves their directed densities equal.

The join obstruction requires additional care: `JoinPartition.data_free`
forbids injective embeddings, so a homomorphism equivalence alone does not
transfer this finite obstruction when isolated colours have been removed.
`outside_join_blowup_of_homs` supplies the missing finite argument. If `M`
bounds all complete original palette orders, a blowup of multiplicity
`(q + 1) * M` has a colour class of size at least `M` in each clone fibre.
Choosing these classes gives a root/data labelling of the reduced palette.
Any all-data supported copy lifts to an injective copy of the full original
palette by using distinct clone labels, including for its isolated colours.
This contradicts the original data-freeness assumption.

The ambient bound `M` affects only this output blowup size. It does not occur
in the hypothesis on `q`. `DirectedDensity.density_blowup_eq` preserves the
singleton density. The final existing pair-face compiler is run on the
unchanged full original family `F`, and returns its `fullPairRootDichotomy`.

## Computability

`finiteTupleSupport`, `finiteSupportPalette`, and `finiteBlowup` use finite
unions, images, and filters with explicit decidable equality. The final
effective transfer file contains no `noncomputable` definitions. The directed
singleton and pair-face realization use the previously proved executable
search procedures.

The noncomputable support retraction is used only in correctness and
termination proofs. It is not an executable step in `computedGraph`. The
existence-only wrapper equips finite types with classical encodings inside
its proof; the effective functions take explicit input encodings.

Compilation checks executable definitions. A complete output graph was not
materialized for the enormous theorem-level parameter; no feasible running
time or output-size estimate is claimed.

## Verification evidence

The following declarations each reported exactly the standard axioms
`[propext, Classical.choice, Quot.sound]`:

- `Palette.outside_join_blowup_of_homs`
- `Palette.ShadowFaceFamily.card_color`
- `Palette.ShadowFaceFamily.directed_density_eq`
- `ShadowCherryTransfer.computedGraph_spec`
- `ShadowCherryTransfer.cherry_transfer`

Scanning all three production files found no `sorry`, `admit`, new `axiom`,
`unsafe`, or `native_decide`.

An executable example used `Fin 5` as the full vertex type and the single
edge `{0, 1, 2}`. Thus two input vertices are isolated. The returned values were:

| Executed expression | Result |
|---|---:|
| `ShadowCherryTransfer.shadowBound isolatedFamily` | 3 |
| Shadow palette tuple count in the identity order | 1 |
| Original `FaceFamily.Color` cardinality | 10 |

This distinguishes the genuine shadow bound from the old ambient-pair
bound, while retaining the original five-vertex family in the compiler.

The `check_chat_continuation` agent independently reviewed the three modules
and confirmed the shadow cardinality, order and isolate preservation,
blowup lifting of injective data copies, and unchanged density. A second
independent read by `general_transfer` reached the same conclusion, including
the final existence wrappers and the fact that `M` only changes output size.
