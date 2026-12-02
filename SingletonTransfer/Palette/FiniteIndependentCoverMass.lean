module

public import SingletonTransfer.Palette.IndependentCoverMass
public import SingletonTransfer.Palette.AverageCoordinateDegree

/-!
# Finite indexed shadow-cover budgets

The index set is the actual collection of roots assigned to a coordinate.
Overlapping independent sets are allowed; the collision estimate uses a
priority partition of their union.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v
variable {V : Type u} [Fintype V]


theorem independent_set_mass_le_shadow (P : Palette 3 V) {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) {b : ℝ} (hb : 0 ≤ b)
    (hshadow : ∀ x, mass μ (P.shadowNonneighbors x) ≤ b)
    (S : Finset V) (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ P.Cooccurs x y) :
    mass μ S ≤ b := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    exact (mass_mono hμ.1 (fun y hy =>
      (mem_shadowNonneighbors P x y).mpr (hS x hx y hy))).trans (hshadow x)
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simpa only [he, mass, Finset.sum_empty] using hb

theorem independent_finset_cover_mass_bounds {Z : Type v} [DecidableEq V] (P : Palette 3 V)
    (J : Finset Z) (S : Z → Finset V) {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (hS : ∀ i ∈ J, ∀ x ∈ S i, ∀ y ∈ S i, ¬ P.Cooccurs x y)
    {b d t : ℝ} (hsmall : ∀ i ∈ J, mass μ (S i) ≤ b)
    (hd : d < P.weightedValue μ) (hcoef : 0 < 3 - 2 * b)
    (hbudget : 1 - d ≤ (3 - 2 * b) * t) :
    mass μ (J.biUnion S) ≤ (J.card : ℝ) * b ∧
      mass μ (J.biUnion S) ^ 2 ≤ (J.card : ℝ) * t := by
  classical
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let U : Fin (Fintype.card J) → Finset V := fun i => S (e i).val
  have h := independent_cover_mass_bounds P U hμ
    (fun i => hS (e i).val (e i).property)
    (fun i => hsmall (e i).val (e i).property) hd hcoef hbudget
  convert h using 3 <;> try simp only [Fintype.card_coe]
  all_goals
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := hx
      refine ⟨e.symm ⟨i, hi⟩, ?_⟩
      simpa only [U, Equiv.apply_symm_apply] using hxi
    · intro hx
      obtain ⟨i, hi⟩ := hx
      exact ⟨(e i).val, (e i).property, hi⟩

end SingletonTransfer.Palette
