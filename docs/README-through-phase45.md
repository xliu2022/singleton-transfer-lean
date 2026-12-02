# From forbidden families to single forbidden hypergraphs — Lean formalization

Paper authors: **Heng Li and Xizhi Liu**.

## Current verified result — phase 45

The general-rank rational singleton algorithm now returns an actual finite graph at the manuscript threshold, with the same output satisfying every required test-density identity and the standard codegree identity. The five-clique cherry density is proved to be exactly `1/3`, closing the numerical effective cherry sequence and explicit all-order palette corollary.

This phase also provides a total executable transfer for every three-coordinate test system and the cherry transfer at the manuscript's exact edge-shadow threshold.

Verification covers **1,545 modules, 167,402 production Lean lines, 7,839 principal axiom queries, and 7,847 statement queries**. Every module has zero warnings. All targets and their full transitive proof dependencies passed independent replay from an empty Lean kernel.

The detailed current proof map is [phase45-general-transfer-and-five-clique.md](docs/phase45-general-transfer-and-five-clique.md). The concise continuation record is [CONTINUE.zh-CN.md](docs/CONTINUE.zh-CN.md). Earlier README text is preserved as [README-through-phase44.md](docs/README-through-phase44.md); historical pending-work statements there describe their respective old phases.

## Main interfaces

| Result | Public declaration | Source |
|---|---|---|
| Ordinary polynomial transfer | `OrdinaryTransfer.effective_ordinary_transfer` | `Theorems/OrdinaryEffectiveTransfer.lean` |
| Uniform polynomial transfer | `UniformPaletteTransfer.effective_uniform_transfer` | `Theorems/UniformTransfer.lean` |
| Vertex-pair polynomial transfer | `VertexPairPaletteTransfer.computedGraph_spec` | `Theorems/EffectiveVertexPairTransfer.lean` |
| General simultaneous rational transfer | `rationalSingletonAlgorithm_spec` | `Theorems/GeneralEffectiveRationalSingleton.lean` |
| Cherry transfer at the exact shadow threshold | `ShadowCherryTransfer.computedGraph_spec` | `Theorems/EffectiveShadowCherryTransfer.lean` |
| Every three-coordinate test system (Table 1) | `ThreeTestTransfer.algorithm_spec` | `Theorems/ThreeTestSystemTransfer.lean` |
| Direct codegree construction | `Direct.density_direct_eq` | `Theorems/DirectCodegree.lean` |
| Five-clique cherry density `1/3` | `CherrySeed.cliqueFive_cherry_density_eq_one_third` | `Theorems/CliqueFiveCherryDensity.lean` |
| Actual numerical sequence and explicit palette | `CherrySeed.explicit_cherry_sequence_spec` | `Theorems/ExplicitCherrySequence.lean` |

All names in the table are under `SingletonTransfer`; all source paths are under `SingletonTransfer/`.

### General rational singleton

`rationalSingletonAlgorithm` is an ordinary executable definition with output type `Σ v : ℕ, KGraph k (Fin v)`. Its input is a nonempty finite family of finite labelled `k`-graphs, each with an edge, `k ≥ 3`, and a natural number `q` at least the computed bound.

Writing `h` for the maximum input order and `T = 2^20 h²`, the threshold is exactly `Q = 8 T choose(T,k)`. The output graph `G` is nonempty, lies outside the actual `q`-root partition class, and simultaneously satisfies

\[
\pi_{\mathcal S}(G)=\Psi_q(\pi_{\mathcal S}(\mathcal F))
\quad\text{whenever }\left|\bigcup\mathcal S\right|=k-1,
\qquad
\pi^{\mathrm{co}}_{k-1}(G)=\Psi_q(\pi^{\mathrm{co}}_{k-1}(\mathcal F)).
\]

No auxiliary obstruction, unconstructed catalogue, regularity premise, or selector oracle is passed to this final interface. The proof establishes termination of the finite search; it does not assert a practical runtime.

### Complete three-coordinate dispatch and shadow threshold

`TestSystem.classifyThree` is executable, and its nine representatives exhaust all 256 test systems after the proved reductions and coordinate permutations. `ThreeTestTransfer.algorithm` returns an actual graph on a finite ordinal for arbitrary `S`; its correctness theorem gives exactly the Table 1 transformation. One computable threshold, independent of `S`, works for every branch.

`ShadowCherryTransfer.computedGraph` uses exactly `2^100 h_*^8`, with `h_*` the maximum number of actual shadow pairs in an input graph. Its intermediate palette restriction and density-preserving finite blow-up retain the original vertex sets, isolated vertices, all vertex orders, and full pair-root dichotomy. The larger ambient-pair count only affects the output size.

### Five-clique and cherry sequence

The finite weighted hole proof constructs its holes and colouring internally. The resulting uncoloured reduced forcing theorem has only actual completion density as a structural hypothesis. An alphabet-independent finite sampler connects it back to actual-host cherry density, retaining forbidden freeness through explicit projection.

The existing executable `CherrySeed.sequenceGraph r` now satisfies

\[
\pi_\Lambda(H_r)=\frac{2r+1}{2r+3}
\]

for every natural `r`, including zero. The sequence starts at `3/5, 5/7, 7/9` for positive `r`, is strictly increasing, and tends to one. The explicitly defined finite rationally weighted palette excludes `H_r` in every vertex order, and its minimum completion mass is exactly the same fraction.

## Build and independent verification

The pinned versions are recorded in `lean-toolchain` and `lake-manifest.json`: Lean **4.35.0-rc2** and mathlib **065356127b1dc0016f66b7283ce0ce2c4055aa55**.

After installing the pinned toolchain and retrieving dependencies:

```sh
lake exe cache get
python3 scripts/rebuild.py
python3 scripts/replay.py
```

The default rebuild compiles from fresh project artifacts. An optional `python3 scripts/rebuild.py --incremental` reuses an artifact only after matching its toolchain, dependency manifest, source and artifact hashes, and checking that no project dependency was rebuilt. Every final axiom query is rerun.

`LEAN_BIN`, `LEAN_EXPORTER`, and `LEAN_CHECKER` can select the pinned `lean`, `leanexport`, and `leanchecker` binaries. The replay script exports the actual proof closure and checks it from an empty kernel, with source freshness checked before and after replay.

The only allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. Production code contains no `sorry`, `admit`, `sorryAx`, new `axiom`, `native_decide`, or `unsafe`. No linter or verification gate was weakened to obtain this result.

Current records:

- `verification/phase45-audit-summary.json`: counts, scope and endpoints.
- `verification/build-results.json`: every source and compiled artifact hash, exit code and warning count.
- `verification/kernel-replay.json`: empty-kernel replay and complete target list.
- `verification/phase45-frozen-sources.json`: frozen production-source hashes.
- `verification/phase45-declarations.json`: restored/new provenance and declarations.
- `verification/phase45-statement-audit.json`: statement-query result.
- `verification/source-scan.json`: forbidden-token scan after stripping nested comments and strings.

The package includes verified project `.olean` files for efficient continuation; the toolchain and dependency caches are not bundled. `scripts/package.py --include-verified-cache` requires a matching successful build and replay before packaging them.

## Precise remaining boundary

The separate `F_{3,2}` numerical codegree examples in `Theorems/Examples.lean` still explicitly assume the cited external baseline `CodegreeDensity.density Direct.f32 = 1/3`. Their direct construction, counts, and general density transformation are proved. This snapshot does not claim that every external theorem cited by the manuscript, or every derived numerical example, has been formalized unconditionally.

The ordinary definitions compile and their termination/correctness theorems are checked. Small finite catalogue, partition and palette cases were evaluated; no astronomically large final singleton was expanded.
