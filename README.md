# From forbidden families to single forbidden hypergraphs — Lean formalization

Paper by **Heng Li and Xizhi Liu**. [Read the paper (PDF)](docs/forbidden_families-original.pdf) or [view the LaTeX source](docs/forbidden_families-original.tex). Lean formalization and maintenance by **Xizhi Liu**, with GPT assistance.

## Palomar statements

The registration interface covers **Theorems 1.1 and 1.2**. Given a finite nonempty family of finite uniform hypergraphs, each containing an edge, the programs compute an integer threshold and finite single forbidden hypergraphs. Above that threshold their densities are explicit transforms of the input densities. The programs receive the input graphs and an integer parameter; they can be evaluated without knowing the input densities.

| Manuscript result | Declarations in `SingletonTransfer.Registry` |
|---|---|
| Theorem 1.1, polynomial transformation | `ordinary_transfer`, `uniform_transfer`, `vertex_pair_transfer` |
| Theorem 1.2, rational transformation | `rational_transfer` (one output for all one-missing-coordinate tests and minimum codegree), `cherry_transfer` |

[Challenge.lean](Challenge.lean) defines the densities, transformations and claims directly from Mathlib. [Solution.lean](Solution.lean) identifies these definitions with the development and connects all five claims to executable constructions. [comparator.json](comparator.json) selects the five theorems, a common threshold and five output algorithms. [formalization.yaml](formalization.yaml) records provenance and scope. Corollary 1.3 and the numerical examples have separate proofs in the library.

## Original manuscript coverage

All **67 numbered manuscript results are accounted for**. **66 original statements are proved**. Lemma **6.11** omits an order condition: this snapshot supplies a finite counterexample to the unrestricted wording and proves the corrected statement. The original manuscript is preserved unchanged. The main transfer theorems use parameters in the proved range.

The formerly external numerical seed `CodegreeDensity.density Direct.f32 = 1/3` is now proved unconditionally, including the 135-vertex, 233-edge example of codegree density `3/5`.

The archived phase-46 snapshot contains **1,630 modules and 177,900 production Lean lines**. Its audit checked 8,326 axiom queries and 8,338 statement queries and replayed the principal proof closure from an empty Lean kernel. The phase documents and their frozen source hashes refer to that snapshot, preserved at commit `7737c30f529cc22e046218c3e6b9ebe37d670ebe`.

## Current proof map

- [Detailed completion report in Chinese](docs/phase46-completion.zh-CN.md).
- [All 67 manuscript statements](docs/manuscript-coverage.zh-CN.md).
- [Machine-readable authoritative theorem map](docs/theorem-map.json).
- [Lemma 6.11 correction and counterexample](docs/lemma6-11-erratum.md).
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
lake build
lake env lean verification/Palomar.lean
python3 scripts/rebuild.py -j 4
python3 verification/check-interfaces.py
python3 scripts/replay.py
```

The default audit rebuild starts from fresh project artifacts. An incremental run adds `--incremental` and checks the toolchain, dependency manifest, source, all five module artifact hashes and unchanged project dependencies before reuse. The final axiom queries always rerun. The conventional Challenge has eleven intentional statement or construction holes. The Solution provides the proofs and executable values.

`LEAN_BIN`, `LEAN_EXPORTER`, and `LEAN_CHECKER` can select the pinned binaries. The replay validates source freshness before and after exporting and checking the full proof closure from an empty environment, with quotient declarations post-checked.

Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. The proof sources contain no proof placeholders or new axioms. The [local verification record](verification/palomar/local-verification.json) gives the comparator result, the registered declarations and the hashes of the audit reports. The [library build](verification/build-results.json) and [kernel replay](verification/kernel-replay.json) cover the wider development. The [Palomar preflight workflow](.github/workflows/palomar-preflight.yml) checks the selected public commit using the pinned upstream Linux verifier.

Source checkouts obtain compilation artifacts through Lake. For a portable archive, `python3 scripts/package.py` includes the submission files. The optional `--include-verified-cache` bundles the public and private module data and IR after a matching successful build and replay. The finite algorithms and their termination proofs are checked symbolically; general final outputs can be astronomically large.

## Licence

The project code is distributed under [Apache-2.0](LICENSE). Two McDiarmid modules adapt StatsMLlib. Their original copyright notices, [upstream licence](SingletonTransfer/Probability/LICENSE-StatsMLlib) and [source revision](SingletonTransfer/Probability/UPSTREAM-StatsMLlib.json) accompany the code.
