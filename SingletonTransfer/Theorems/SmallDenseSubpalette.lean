module

public import SingletonTransfer.Palette.EmpiricalWeights

/-!
# A small dense induced palette with an integer-count weighting

The selected support comes from an actual finite sample. Its weighting uses
integer multiplicities summing to the prescribed sample size, so the witness
belongs to the finite catalogue of weightings with that denominator.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {V : Type u} [Fintype V] {k m : ℕ} {γ : ℝ}

/-- A strict density gap supplies a support of at most `m` colors and natural
multiplicities summing to `m`, with the required strict induced value. -/
theorem exists_small_dense_subpalette_of_weighted_gap
    (P : Palette k V) (hP : P.Rainbow) {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (hm : 0 < m) (hgap : γ < weightedValue P μ - (k.choose 2 : ℝ) / (m : ℝ)) :
    ∃ s : Finset V, s.card ≤ m ∧ ∃ n : s → ℕ,
      (∑ a, n a) = m ∧
      IsProbabilityWeight (fun a => (n a : ℝ) / (m : ℝ)) ∧
      γ < weightedValue (P.induce s) (fun a => (n a : ℝ) / (m : ℝ)) := by
  classical
  have hmean := hgap.trans_le (weightedValue_sub_choose_div_le_mean_empirical P hP hμ hm)
  obtain ⟨x, _hpos, hx⟩ := exists_pos_weight_of_lt_mean
    (isProbabilityWeight_pi (fun _ : Fin m => hμ)) hmean
  refine ⟨sampleSupport x, card_sampleSupport_le x, fun a => empiricalCount x a.val,
    sum_empiricalCount_sampleSupport x, isProbabilityWeight_empiricalWeight_sampleSupport x hm, ?_⟩
  rw [weightedValue_empiricalWeight_induce P x hm]
  exact hx

/-- The manuscript's empirical approximation from an optimal weighting. -/
theorem exists_small_dense_subpalette [Nonempty V]
    (P : Palette k V) (hP : P.Rainbow) (hm : 0 < m)
    (hgap : γ < lagrangian P - (k.choose 2 : ℝ) / (m : ℝ)) :
    ∃ s : Finset V, s.card ≤ m ∧ ∃ n : s → ℕ,
      (∑ a, n a) = m ∧
      IsProbabilityWeight (fun a => (n a : ℝ) / (m : ℝ)) ∧
      γ < weightedValue (P.induce s) (fun a => (n a : ℝ) / (m : ℝ)) := by
  obtain ⟨μ, hμ, hopt⟩ := exists_weightedValue_eq_lagrangian P
  apply exists_small_dense_subpalette_of_weighted_gap P hP hμ hm
  simpa only [hopt] using hgap

end SingletonTransfer.Palette
