# Independent review: K5 cleaning and the actual-host cherry criterion

Reviewed by the K5 cleaning / preprocessing agent. Snapshot time: 2026-11-30T08:44:15.067860+00:00.

## Outcome

No logical defect or quantifier-order defect was found in the reviewed source. The cleaning theorem and both sampling variants are complete Lean proofs. The actual-host density criterion uses the original cherry test density and an actual reduced graph. The finite growth iteration is correctly assembled. Update 2026-11-30T08:52:05.065379+00:00: the parent reports that the completed growth dependency chain and `K5FewBadHoles.lean` have now compiled from source with exit code 0 and no warnings. The only change in the reviewed iteration file replaces an `add_le_add_right` proof step with `linarith`; its interface and mass-gain invariant are unchanged. Final forcing and numerical endpoint integration remain separate from this review.

## Compiled cleaning and axiom audit

The following production modules were compiled from their current source with Lean 4.35.0-rc2 through the restored runner, returning exit code 0 with no warnings:

- `K5HoleCleaning.lean`: centered bad cherries, conditional mass estimates, Claim 4.21, and positive mass for both colours.
- `K5CleaningSample.lean`: arbitrary activation predicates, the single-row bound, simultaneous samples with both colours, and simultaneous samples without colour assumptions.
- `K5HoleBicolourization.lean`: the actual finite uniform bicoloured pair system, including both-colour positivity, monochromatic completion density at least `1/3 + ε/8`, and five-clique freeness.
- `K5LinkPreprocessing.lean`: full weighted finite Corollaries 4.4, 4.7 and 4.8.

The runner also completed `#print axioms` for each theorem below with exit code 0. Every reported axiom set was exactly `{propext, Classical.choice, Quot.sound}`:

1. `PairSystem.exists_clean_bicoloured_pair_system`.
2. `K5Sampling.exists_clean_completion_sample`.
3. `K5Sampling.exists_clean_relation_sample`.
4. `PairSystem.exists_preprocessed_links`.
5. `K5Sampling.exists_completion_dense_sample_parameters`.
6. `K5Sampling.sampledGraph_freeFamily`.
7. `CherryDensity.density_le_of_reduced_completion_forcing`.

The axiom audit loads the compiled proof terms and checks their transitive axiom dependencies. A source scan over these modules, `K5LinkHoles.lean`, `K5PairTransversals.lean`, and `K5FewBadHoles.lean` found no `sorry`, `admit`, new `axiom`, `native_decide`, or `unsafe` declaration.

## Review of K5CompletionSample.lean

**Parameter order.** For a fixed finite index type and a positive degree loss `δ`, the sample size `ℓ` and rare-pair tolerance `τ` are chosen before the original alphabet size `M`, its constituents `B`, and its degree target `d`. The test family is `Face 3 I × Fin 3`, so every free coordinate is included. Its size is independent of `M`.

**Actual completion lines.** The bad event is the original condition `uniformCompletionDegree (B e) i z < d`. Its two-input probability is identified with its cardinality divided by `M²`; positivity of `M` justifies the division. The relation passed to the sampler inserts the sampled completion in coordinate `i` with `Fin.insertNth`. The final proof identifies this tuple pointwise with `Function.update x i c` in the actual sampled constituent. Therefore the output is the established `ReducedGraph.CompletionDense (d - δ)` property, including all input labels and all three free coordinates.

**Projection of forbidden embeddings.** `sampledGraph_freeFamily` preserves the original index embedding and composes each pair colour with the corresponding sample map. Every sampled constituent edge projects directly by `mem_sampledPalette`. Repetitions among sampled labels cause no loss: the reduced embedding retains its injective index map, and every pair is mapped to its genuine original class. This is a direct embedding construction, not an added freeness assumption.

## Review of Density/CherryCompletionCriterion.lean

The proof starts with an actual cherry-admissible density `d > a`, takes `δ = (d-a)/3`, and obtains a finite reduced forcing size for `a + δ`. It then fixes the sample parameters before requesting the actual-host near-completion approximation. Only after all these choices does it select a large forbidden-free host from the admissibility hypothesis.

The approximation supplies almost all completion lines at level `d-δ`. The sample preserves every line at level `d-2δ`, and the exact identity `d-2δ = a+δ` reaches the forcing threshold. Forbidden freeness is transported by the explicit projection above. The assumption `a ≥ 0` gives the positive host density required by the approximation theorem; the admissibility hypothesis supplies `d ≤ 1`. The final bound is on the original `CherryDensity.density F`, with no substitution of another density notion.

## Review of K5FewBadHoles.lean

The induction chooses each new error tolerance and each new index threshold before the ambient index type, alphabet, probability law and system. In the successor step, the previous iteration is asked for at least `max t N₁` indices, so the final growth step has the required domain. Restriction and error monotonicity carry the early-success branch to the requested error and index bound.

The induction invariant adds `s * γ / 2` to the mass of the **actual union** `Φ i j ∪ Ψ i j` for every remaining pair. The final step chooses `s > 2/γ`, so this gain exceeds one. Because the initial union mass is nonnegative and every final union has probability mass at most one, the growth branch is impossible on a set containing two distinct indices. The request for `max t 2` ensures that such a pair exists. Thus the remaining branch provides both holes and all centered orientations of the required few-bad-cherry property. No count of added modules or extraneous progress measure enters this argument.

The source-level induction uses the proved `exists_hole_growth` interface. Its compilation against the completed growth module has now succeeded with exit code 0 and no warnings, as reported by the parent; no external growth assumption remains in the exported theorem.

## Source snapshot

These hashes identify the exact reviewed source versions. Subsequent edits should be checked against this snapshot.

| Source | SHA-256 |
| --- | --- |
| `SingletonTransfer/Cherry/K5HoleBicolourization.lean` | `053b8aa73bb77a09c9244dd3977a966d3bb86733d15d0f029ce926ceff4c417d` |
| `SingletonTransfer/Cherry/K5HoleCleaning.lean` | `21a8e5f1f4ef327a056eeb4b599b2f73aaa05571afc94f0844b7f01ece9c5f28` |
| `SingletonTransfer/Cherry/K5CleaningSample.lean` | `79626202261bd0ca9bbdc447fb8251d8e4ce58d183dbf4f68fdc290a28df76a8` |
| `SingletonTransfer/Cherry/K5LinkPreprocessing.lean` | `dc5eb37f7ce91237755fa0295e21d2645dd2ebabcb8b89d79f82c35f8ac87ba3` |
| `SingletonTransfer/Cherry/K5CompletionSample.lean` | `24e6b0e5aa3d30ffac2071520b747c34523e1d6cce4c22e2184f1d7766c247a4` |
| `SingletonTransfer/Density/CherryCompletionCriterion.lean` | `e0b9455e0dce379e2e37e98cbc72135d84d33cfdb019c6bcc4addf5c030b4663` |
| `SingletonTransfer/Cherry/K5FewBadHoles.lean` | `f4016b747317eee4d5db1e4c20a18564fa208f61dae65ed67af73f109371e5a8` |

## Mathematical reference

The bad-cherry convention and bicolourization target agree with Sections 4.7–4.8 of Berger–Piga–Reiher–Rödl–Schacht, *Turán density of cliques of order five in 3-uniform hypergraphs with quasirandom links*, arXiv:2206.07354. Bad cherries use completion mass **outside** the other hole, with threshold `≥ γ`; cleaning uses `γ = ε/12`. The implementation proves the actual finite weighted statements and the sample existence theorem.

Primary author PDF: https://sipiga.github.io/pieeK5.pdf
