module

public import SingletonTransfer.Cherry.K5HoleMass
public import SingletonTransfer.Weighted.IndependentMoments

/-! A lower bound on every middle completion gives the actual triple mass. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset K5Averaging Palette WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {X : Type v} [Fintype X]

theorem tripleMass_middle_expansion (A : PairSystem I X) (μ : X → ℝ) (i j k : I)
    (U V W : Finset X) :
    A.tripleMass μ i j k U V W = mean μ (fun a => mean μ (fun c =>
      if a ∈ U ∧ c ∈ W then event μ (fun b => b ∈ V ∧ A.Edge i j k a b c) else 0)) := by
  rw [tripleMass_expansion]
  apply congrArg (mean μ)
  funext a
  rw [mean_swap μ μ]
  apply congrArg (mean μ)
  funext c
  by_cases ha : a ∈ U <;> by_cases hc : c ∈ W <;> simp [ha, hc, event, mean]

theorem tripleMass_lower_of_middle_sections (A : PairSystem I X) {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (i j k : I) (U V W : Finset X) {δ : ℝ}
    (h : ∀ a ∈ U, ∀ c ∈ W, δ ≤ event μ (fun b => b ∈ V ∧ A.Edge i j k a b c)) :
    δ * mass μ U * mass μ W ≤ A.tripleMass μ i j k U V W := by
  rw [tripleMass_middle_expansion]
  have hmean : mean μ (fun a => mean μ (fun c =>
      δ * indicator U a * indicator W c)) ≤
      mean μ (fun a => mean μ (fun c =>
        if a ∈ U ∧ c ∈ W then event μ (fun b => b ∈ V ∧ A.Edge i j k a b c) else 0)) := by
    apply mean_mono hμ
    intro a
    apply mean_mono hμ
    intro c
    by_cases ha : a ∈ U <;> by_cases hc : c ∈ W
    · simpa only [indicator, ha, hc, ite_true, true_and, mul_one] using h a ha c hc
    · simp only [indicator, ha, hc, ite_true, ite_false, and_false, mul_one, mul_zero, le_refl]
    · simp only [indicator, ha, hc, ite_true, ite_false, false_and, zero_mul, mul_zero, le_refl]
    · simp only [indicator, ha, hc, ite_false, false_and, mul_zero, le_refl]
  have he : mean μ (fun a => mean μ (fun c => δ * indicator U a * indicator W c)) =
      δ * mass μ U * mass μ W := by
    simp only [mean_const_mul, mean_indicator, mean_mul_const]
  exact he ▸ hmean

end SingletonTransfer.Cherry.PairSystem
