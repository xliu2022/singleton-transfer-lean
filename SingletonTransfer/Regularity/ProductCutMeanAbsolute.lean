module

public import SingletonTransfer.Regularity.ProductCutRegularity
public import SingletonTransfer.Weighted.LawMixture

/-! An actual weighted absolute-error bound controls every product-cut test. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity

open WeightedKernel

universe u v
variable {J : Type u} {X : J → Type v} [Fintype J] [DecidableEq J]
  [∀ i, Fintype (X i)]

theorem productCutBound_of_mean_abs {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i x, 0 ≤ μ i x) {f : (∀ i, X i) → ℝ} {ε : ℝ}
    (h : mean (piWeight μ) (fun x => |f x|) ≤ ε) : ProductCutBound μ f ε := by
  intro Z
  have hw : ∀ x, 0 ≤ piWeight μ x := piWeight_nonneg hμ
  rw [inner_eq_mean_mul]
  apply (abs_mean_le_mean_abs hw _).trans
  apply (mean_mono hw ?_).trans h
  intro x
  unfold indicator
  split_ifs <;> simp only [mul_one, mul_zero, abs_zero, le_refl, abs_nonneg]

end SingletonTransfer.Regularity
