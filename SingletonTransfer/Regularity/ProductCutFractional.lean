module

public import SingletonTransfer.Regularity.ProductCutRegularity
public import SingletonTransfer.Weighted.FiniteRounding

/-! Product-cut bounds apply to genuine fractional products without size loss. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity

open WeightedKernel
open scoped BigOperators

universe u v
variable {J : Type u} {X : J → Type v} [Fintype J] [DecidableEq J]
  [∀ i, Fintype (X i)]

theorem ProductCutBound.fractional {μ : ∀ i, X i → ℝ}
    {f : (∀ i, X i) → ℝ} {ε : ℝ} (hcut : ProductCutBound μ f ε)
    (g : ∀ i, X i → ℝ) (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1) :
    |inner (piWeight μ) f (fun x => ∏ i, g i (x i))| ≤ ε := by
  classical
  rw [inner_product_rounding (piWeight μ) f hg]
  have hprob := isProbabilityWeight_rounding hg
  apply abs_le.mpr
  constructor
  · have h := mean_mono hprob.1 (fun σ => (abs_le.mp (hcut (roundedBox σ))).1)
    simpa only [mean_const hprob] using h
  · have h := mean_mono hprob.1 (fun σ => (abs_le.mp (hcut (roundedBox σ))).2)
    simpa only [mean_const hprob] using h

end SingletonTransfer.Regularity
