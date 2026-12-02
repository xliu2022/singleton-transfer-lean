module

public import SingletonTransfer.Weighted.BoxMean
public import SingletonTransfer.Weighted.SetSections

/-! # Finite weighted Markov bounds with arbitrary nonnegative atoms -/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u
variable {X : Type u} [Fintype X]

attribute [local instance] Classical.propDecidable

theorem threshold_mul_mass_superlevel_le_mean {μ g : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hg : ∀ x, 0 ≤ g x) (a : ℝ) :
    a * mass μ (Finset.univ.filter fun x => a < g x) ≤ mean μ g := by
  classical
  let S := Finset.univ.filter fun x => a < g x
  have hpoint (x : X) : a * indicator S x ≤ g x := by
    by_cases hx : a < g x
    · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      simpa only [indicator, hxS, ite_true, mul_one] using hx.le
    · have hxS : x ∉ S := fun h => hx (Finset.mem_filter.mp h).2
      simpa only [indicator, hxS, ite_false, mul_zero] using hg x
  have h := mean_mono hμ hpoint
  rw [mean_const_mul, mean_indicator] at h
  exact h

theorem mass_superlevel_le_mean_div {μ g : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hg : ∀ x, 0 ≤ g x) {a : ℝ} (ha : 0 < a) :
    mass μ (Finset.univ.filter fun x => a < g x) ≤ mean μ g / a := by
  apply (le_div_iff₀ ha).mpr
  simpa only [mul_comm] using threshold_mul_mass_superlevel_le_mean hμ hg a

end SingletonTransfer.WeightedKernel
