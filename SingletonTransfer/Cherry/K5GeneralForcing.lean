module

public import SingletonTransfer.Cherry.K5FewBadHoles
public import SingletonTransfer.Cherry.K5HoleBicolourization
public import SingletonTransfer.Cherry.K5BicolouredFinite

/-!
# Five-clique forcing without a prescribed colouring

The two holes and the subsequent colouring are constructed inside the
proof. The hypothesis is the actual completion density of the original
pair system, on every distinct triple and every pair of colours.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset WeightedKernel K5Averaging Palette

universe u v
attribute [local instance] Classical.propDecidable

private def pullbackHole {I J X : Type*} (Φ : PairSet I X) (f : J → I) : PairSet J X where
  sets i j := Φ (f i) (f j)
  symmetric i j := Φ.symmetric (f i) (f j)

/-- The index threshold is uniform in the finite alphabet and its
probability law. No colouring, holes or cleaning hypothesis is supplied
by the caller. -/
theorem exists_general_five_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ (I : Type u) [LinearOrder I] [Fintype I]
      (X : Type v) [Fintype X], N ≤ Fintype.card I →
      ∀ (μ : X → ℝ), IsProbabilityWeight μ → ∀ A : PairSystem I X,
        A.CompletionDense μ (1 / 3 + ε) → Nonempty A.FiveWitness := by
  obtain ⟨t, _ht, hforce⟩ := exists_bicoloured_five_bound.{0,0}
    (show 0 < ε / 8 by positivity)
  obtain ⟨ℓ, hℓ, error, he, hclean⟩ := exists_clean_bicoloured_pair_system.{v} t hε
  obtain ⟨n, hn⟩ := exists_two_holes_with_few_bad_cherries.{u,v} he
    (show 0 < ε / 12 by positivity) (show ε / 12 ≤ ε by linarith) t
  refine ⟨max n 5, le_max_right _ _, ?_⟩
  intro I instOrder instFinite X instX hI μ hμ A hdense
  by_contra hfree
  obtain ⟨K, _, hcK, Φ, Ψ, hΦ, hΨ, hdis, hfew⟩ :=
    hn I X A μ hμ univ (by simpa only [card_univ] using (le_max_left n 5).trans hI)
      ⟨hdense, hfree⟩
  let f : Fin t ↪ I := (K.orderEmbOfFin hcK).toEmbedding
  have hf (a : Fin t) : f a ∈ K := K.orderEmbOfFin_mem hcK a
  let Φ' := pullbackHole Φ f
  let Ψ' := pullbackHole Ψ f
  have hΦ' : HasWidth μ univ Φ' (1 / 3 + ε) := by
    intro i _ j _ hij
    exact hΦ.1 (f i) (hf i) (f j) (hf j) (f.injective.ne hij)
  have hΨ' : HasWidth μ univ Ψ' (1 / 3 + ε) := by
    intro i _ j _ hij
    exact hΨ.1 (f i) (hf i) (f j) (hf j) (f.injective.ne hij)
  have hdis' : DisjointAt μ univ Φ' Ψ' ε := by
    intro i _ j _ hij
    exact hdis (f i) (hf i) (f j) (hf j) (f.injective.ne hij)
  have hfew' : (A.reindex f).FewBadCherries μ univ Φ' Ψ' (ε / 12) error := by
    intro i _ j _ k _ hij hik hjk
    exact hfew (f i) (hf i) (f j) (hf j) (f k) (hf k)
      (f.injective.ne hij) (f.injective.ne hik) (f.injective.ne hjk)
  obtain ⟨B, colour, hB, hdegree, hBfree⟩ :=
    hclean X (A.reindex f) μ hμ Φ' Ψ' (hdense.reindex f) (FreeFive.reindex hfree f)
      hΦ' hΨ' hdis' hfew'
  exact hBfree (hforce (Fin t) (Fin ℓ) (by simp) (uniformFinWeight ℓ)
    (isProbabilityWeight_uniformFinWeight hℓ) B colour hB hdegree)

end SingletonTransfer.Cherry.PairSystem
