module

public import SingletonTransfer.Weighted.NormalizedRestriction

/-! Actual finite conditioning loses at most the removed mass on a bounded test. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

omit [Fintype V] in
theorem mass_mul_mean_normalizedRestriction (μ : V → ℝ) (S : Finset V)
    (hS : mass μ S ≠ 0) (f : V → ℝ) :
    mass μ S * mean (normalizedRestriction μ S) (fun x => f x.val) =
      ∑ x ∈ S, μ x * f x := by
  rw [mean, Finset.mul_sum]
  have he (x : S) : mass μ S * (normalizedRestriction μ S x * f x.val) =
      μ x.val * f x.val := by
    unfold normalizedRestriction
    field_simp
  simp_rw [he]
  exact Finset.sum_coe_sort S (fun x => μ x * f x)

theorem mean_normalizedRestriction_ge_sub {μ : V → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (S : Finset V) (hS : 0 < mass μ S)
    (f : V → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    mean μ f - mass μ Sᶜ ≤
      mean (normalizedRestriction μ S) (fun x => f x.val) := by
  classical
  have hdecomp : mean μ f =
      mass μ S * mean (normalizedRestriction μ S) (fun x => f x.val) +
        ∑ x ∈ Sᶜ, μ x * f x := by
    rw [mass_mul_mean_normalizedRestriction μ S hS.ne']
    exact (Finset.sum_add_sum_compl S (fun x => μ x * f x)).symm
  have hsmall : (∑ x ∈ Sᶜ, μ x * f x) ≤ mass μ Sᶜ :=
    Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hμ.1 x) (hf x).2
  have hmean0 : 0 ≤ mean (normalizedRestriction μ S) (fun x => f x.val) :=
    mean_nonneg (isProbabilityWeight_normalizedRestriction hμ.1 S hS).1
      (fun x => (hf x.val).1)
  have hmul := mul_le_of_le_one_left hmean0 (mass_le_one hμ S)
  linarith only [hdecomp, hsmall, hmul]

end SingletonTransfer.WeightedKernel
