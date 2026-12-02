module

public import SingletonTransfer.Palette.HomDensityWeights
public import SingletonTransfer.Palette.Induced
public import SingletonTransfer.Weighted.NormalizedRestriction

/-! A normalized retained color set contributes its exact probability factor. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {I : Type u} {V : Type v} [Fintype I] [Fintype V]

theorem mass_pow_mul_homDensity_induce_le
    (A : Palette k I) (P : Palette k V) {μ : V → ℝ}
    (hμ : ∀ v, 0 ≤ μ v) (S : Finset V) (hS : 0 < mass μ S) :
    (mass μ S) ^ Fintype.card I *
      homDensity A (P.induce S) (normalizedRestriction μ S) ≤ homDensity A P μ := by
  classical
  rw [induce, homDensity_clone, pushWeight_normalizedRestriction]
  have hpoint (x : V) : mass μ S * conditionedOn μ S x ≤ μ x := by
    by_cases hx : x ∈ S
    · rw [conditionedOn, ite_eq_left hx]
      exact le_of_eq (by field_simp)
    · simpa only [conditionedOn, hx, ite_false, mul_zero] using hμ x
  unfold homDensity mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f _
  change (mass μ S) ^ Fintype.card I * (∏ i, conditionedOn μ S (f i)) ≤ ∏ i, μ (f i)
  rw [show (mass μ S) ^ Fintype.card I = (∏ _i : I, mass μ S) by
    simp only [Finset.prod_const, Finset.card_univ]]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀
    (fun i _ => mul_nonneg hS.le
      ((isProbabilityWeight_conditionedOn hμ S hS).1 (f i)))
    (fun i _ => hpoint (f i))

end SingletonTransfer.Palette
