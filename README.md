# Single forbidden hypergraphs in Lean

This repository contains the Lean formalizations of two papers by **Heng Li and Xizhi Liu**. **Xizhi Liu** maintains both Lean developments.

| Paper | Manuscript | Palomar interface |
|---|---|---|
| *From forbidden families to single forbidden hypergraphs* | [PDF](docs/forbidden_families-original.pdf) · [LaTeX](docs/forbidden_families-original.tex) | [Registered density-transfer theorems](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000085&version=1) · [Comparator configuration](comparator.json) |
| *Transferring Turán densities and extremal structures to single forbidden hypergraphs* | [PDF](docs/structural-manuscript.pdf) · [LaTeX](docs/structural-manuscript.tex) · [Bibliography](docs/references.bib) | [Structural transfer and stability spectrum](StructureChallenge.lean) · [Comparator configuration](structure-comparator.json) |

## Structural transfer and stability spectrum

**Theorem 1.1** associates a single forbidden hypergraph `H` to a nonempty finite family of uniform hypergraphs of rank at least three, each containing an edge. For every sufficiently large selector parameter, the same `H` realizes the density transformation, a homeomorphism between the extremal limit spaces, recovery and lifting of finite near-extremal hypergraphs, and equality of stability numbers. The limit map and both finite constructions use the same optimizing masses. **Corollary 1.2** gives, for every positive integer and for infinity, a single forbidden triple system with that stability number.

| Declaration in `SingletonTransfer.StructureRegistry` | Role |
|---|---|
| `structural_transfer` | Theorem 1.1, including the formula for each coordinate of the homeomorphism |
| `stability_spectrum` | Corollary 1.2 |
| `threshold`, `target` | The computable bound on the selector parameter and the common forbidden hypergraph in finite labels |

[StructureChallenge.lean](StructureChallenge.lean) specifies the statements using Mathlib. [StructureSolution.lean](StructureSolution.lean) connects them to the proof library. The threshold is executable. The target uses classical enumeration to relabel the finite catalogue on a finite ordinal.

The structural manuscript credits GPT with generating all of its mathematical proofs. GPT also wrote most of the original Lean formalization of the structural results. GPT-6 Codex ported that code to public Lean modules and prepared the Palomar interface and mechanical checks.

The [theorem map](verification/structure-theorem-map.json) identifies the proofs for the 18 numbered items in Sections 1–5, including Definition 5.1. Section 6 applications are outside the recorded scope. The [metadata](palomar/structure/formalization.yaml), [local verification record](verification/structure-palomar/local-verification.json), and [Linux preflight workflow](.github/workflows/palomar-structure-preflight.yml) refer to this paper.

## Density-transfer theorems

The registration interface covers **Theorems 1.1 and 1.2**. Given a finite nonempty family of finite uniform hypergraphs, each containing an edge, the programs compute an integer threshold and finite single forbidden hypergraphs. Above that threshold their densities are explicit transforms of the input densities. The programs receive the input graphs and an integer parameter; they can be evaluated without knowing the input densities.

| Manuscript result | Declarations in `SingletonTransfer.Registry` |
|---|---|
| Theorem 1.1, polynomial transformation | `ordinary_transfer`, `uniform_transfer`, `vertex_pair_transfer` |
| Theorem 1.2, rational transformation | `rational_transfer` (one output for all one-missing-coordinate tests and minimum codegree), `cherry_transfer` |

[Challenge.lean](Challenge.lean) defines the densities, transformations and claims directly from Mathlib. [Solution.lean](Solution.lean) identifies these definitions with the development and connects all five claims to executable constructions. [comparator.json](comparator.json) selects the five theorems, a common threshold and five output algorithms. [formalization.yaml](formalization.yaml) records provenance and scope. Corollary 1.3 and the numerical examples have separate proofs in the library.

## Coverage of the density paper

All **67 numbered manuscript results are accounted for**. **66 original statements are proved**. Lemma **6.11** omits an order condition: this snapshot supplies a finite counterexample to the unrestricted wording and proves the corrected statement. The original manuscript is preserved unchanged. The main transfer theorems use parameters in the proved range.

The formerly external numerical seed `CodegreeDensity.density Direct.f32 = 1/3` is now proved unconditionally, including the 135-vertex, 233-edge example of codegree density `3/5`.

The archived phase-46 snapshot contains **1,630 modules and 177,900 production Lean lines**. Its audit checked 8,326 axiom queries and 8,338 statement queries and replayed the principal proof closure from an empty Lean kernel. The phase documents and their frozen source hashes refer to that snapshot, preserved at commit `7737c30f529cc22e046218c3e6b9ebe37d670ebe`.

## Proof map for the density paper

- [Detailed completion report in Chinese](docs/phase46-completion.zh-CN.md).
- [All 67 manuscript statements](docs/manuscript-coverage.zh-CN.md).
- [Machine-readable authoritative theorem map](docs/theorem-map.json).
- [Lemma 6.11 correction and counterexample](docs/lemma6-11-erratum.md).
- [Continuation record](docs/CONTINUE.zh-CN.md).

The current map supersedes historical pending-work entries in the phase-45 archive. The older conditional F32 examples remain compatible; their new unconditional endpoints discharge the old premise.

## Main library declarations for the density paper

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
lake env lean verification/PalomarStructure.lean
lake env lean verification/StructureAxioms.lean
lake env lean verification/StructureStatements.lean
python3 scripts/rebuild.py -j 4
python3 verification/check-interfaces.py
python3 scripts/replay.py
```

The default audit rebuild starts from fresh project artifacts. An incremental run adds `--incremental` and checks the toolchain, dependency manifest, source, all five module artifact hashes and unchanged project dependencies before reuse. The final axiom queries always rerun. The two independent Challenge files have eleven and four intentional statement or construction holes respectively. Each Solution supplies the corresponding proofs and definitions.

`LEAN_BIN`, `LEAN_EXPORTER`, and `LEAN_CHECKER` can select the pinned binaries. The replay validates source freshness before and after exporting and checking the full proof closure from an empty environment, with quotient declarations post-checked.

Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. The [local verification record for the density paper](https://github.com/xliu2022/singleton-transfer-lean/blob/eb5aa7f860634f80ce1423f0cb63e97fb1649d19/verification/palomar/local-verification.json) gives the comparator result, the registered declarations and the report hashes at the registered commit. The [library build](verification/build-results.json) and [kernel replay](verification/kernel-replay.json) record their source and target sets. Each paper has its own preflight workflow.

Source checkouts obtain compilation artifacts through Lake. For a portable archive, `python3 scripts/package.py` includes the submission files. The optional `--include-verified-cache` bundles the public and private module data and IR after a matching successful build and replay. The finite algorithms and their termination proofs are checked symbolically; general final outputs can be astronomically large.

## Licence

The project code is distributed under [Apache-2.0](LICENSE). Two McDiarmid modules adapt StatsMLlib. Their original copyright notices, [upstream licence](SingletonTransfer/Probability/LICENSE-StatsMLlib) and [source revision](SingletonTransfer/Probability/UPSTREAM-StatsMLlib.json) accompany the code.
