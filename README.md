# From forbidden families to single forbidden hypergraphs — Lean formalization

Paper authors: **Heng Li and Xizhi Liu**.

## Current verified snapshot — phase 46

All **67 numbered manuscript results are accounted for**. **66 original statements are proved**. Lemma **6.11** omits an order condition: this snapshot supplies a finite counterexample to the unrestricted wording and proves the corrected statement. The original manuscript is preserved unchanged. The main transfer theorems use parameters in the proved range.

The formerly external numerical seed `CodegreeDensity.density Direct.f32 = 1/3` is now proved unconditionally, including the 135-vertex, 233-edge example of codegree density `3/5`.

Verification covers **1,630 modules, 177,900 production Lean lines, 8,326 axiom queries, and 8,338 statement queries**. All modules compile with zero warnings. Every audited target and its full transitive proof closure passed independent replay from an empty Lean kernel.

## Current proof map

- [Detailed completion report in Chinese](docs/phase46-completion.zh-CN.md).
- [All 67 manuscript statements](docs/manuscript-coverage.zh-CN.md).
- [Machine-readable authoritative theorem map](docs/theorem-map.json).
- [Lemma 6.11 correction and counterexample](docs/lemma6-11-erratum.md).
- [Unchanged manuscript source](docs/forbidden_families-original.tex).
- [Continuation record](docs/CONTINUE.zh-CN.md).

The current map supersedes historical pending-work entries in the phase-45 archive. The older conditional F32 examples remain compatible; their new unconditional endpoints discharge the old premise.

## Main public interfaces

All names below lie under `SingletonTransfer`.

| Result | Declaration |
|---|---|
| General simultaneous rational transfer | `rationalSingletonAlgorithm_spec` |
| Every three-coordinate test system | `ThreeTestTransfer.algorithm_spec` |
| Exact edge-shadow cherry threshold | `ShadowCherryTransfer.computedGraph_spec` |
| Finite manuscript root concentration | `KGraph.manuscript_root_concentration_finite` |
| Finite zero/one-core product selector | `SingleCoreAxis.higher_face_product_selector_finite` |
| Exact root extension bound | `Palette.exists_rootClass_obstruction_at_manuscript_bound` |
| Exact quantitative root stability | `Palette.exists_manuscript_stable_blocks_of_rootClass_hom` |
| Directed product, original finite parameters | `Palette.directed_guarded_selector_manuscript` |
| Literal manuscript incidence representation | `CherryDensity.density_eq_directed_manuscript_incidence` |
| Arbitrary directed physical realization | `ManuscriptDirectedCompiler.graph_spec` |
| Unconditional F32 codegree density | `F32.f32_density` |
| Unconditional numerical example | `Direct.f32_first_unconditional` |
| Five-clique cherry density | `CherrySeed.cliqueFive_cherry_density_eq_one_third` |
| Corrected complete-clique marginals | `Palette.exists_directed_complete_marginals_bounded_order` |

## Build and independent verification

Pinned runtime: Lean **4.35.0-rc2**, mathlib **065356127b1dc0016f66b7283ce0ce2c4055aa55**.

```sh
lake exe cache get
python3 scripts/rebuild.py
python3 verification/check-interfaces.py
python3 scripts/replay.py
```

The default rebuild starts from fresh project artifacts. `python3 scripts/rebuild.py --incremental` reuses a successful artifact only after verifying the toolchain, dependency manifest, source and artifact hashes, and unchanged project dependencies. Every final axiom query always reruns.

`LEAN_BIN`, `LEAN_EXPORTER`, and `LEAN_CHECKER` can select the pinned binaries. The replay validates source freshness before and after exporting and checking the full proof closure from an empty environment, with quotient declarations post-checked.

Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. Production code contains no `sorry`, `admit`, `sorryAx`, new `axiom`, `native_decide`, or `unsafe`. Current verification records are in `verification/phase46-audit-summary.json`, `build-results.json`, `kernel-replay.json`, and `phase46-frozen-sources.json`.

The package includes verified project `.olean` files for incremental continuation; the toolchain and dependency caches are separate. Packaging them requires a matching successful build and replay. Ordinary finite algorithms and their termination proofs are checked; astronomically large final outputs have not been evaluated, and no practical runtime bound is claimed.
