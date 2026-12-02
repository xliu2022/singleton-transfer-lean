module

public import SingletonTransfer.Weighted.LawDistance
public import SingletonTransfer.Weighted.CoordinateSlices

/-!
# Conditioning an actual finite probability weight on a color set

The normalized restriction is an actual finite probability distribution.
Its full-space law differs from the original law by exactly twice the
deleted mass, so every bounded product test has a dimension-only loss.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u
variable {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

def normalizedRestriction (μ : V → ℝ) (C : Finset V) : C → ℝ :=
  fun x => μ x.val / mass μ C

def conditionedOn (μ : V → ℝ) (C : Finset V) : V → ℝ :=
  fun x => if x ∈ C then μ x / mass μ C else 0

omit [Fintype V] in
theorem isProbabilityWeight_normalizedRestriction {μ : V → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (C : Finset V) (hC : 0 < mass μ C) :
    Palette.IsProbabilityWeight (normalizedRestriction μ C) := by
  constructor
  · intro x
    exact div_nonneg (hμ _) hC.le
  · simp only [normalizedRestriction, div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort C μ]
    exact mul_inv_cancel₀ hC.ne'

omit [Fintype V] in
theorem pushWeight_normalizedRestriction (μ : V → ℝ) (C : Finset V) :
    Palette.pushWeight (Subtype.val : C → V) (normalizedRestriction μ C) =
      conditionedOn μ C := by
  classical
  funext x
  simp only [Palette.pushWeight, Finset.sum_filter, normalizedRestriction, conditionedOn]
  rw [Finset.sum_coe_sort C (fun z : V => if z = x then μ z / mass μ C else 0)]
  simp only [Finset.sum_ite_eq']

theorem isProbabilityWeight_conditionedOn {μ : V → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (C : Finset V) (hC : 0 < mass μ C) :
    Palette.IsProbabilityWeight (conditionedOn μ C) := by
  rw [← pushWeight_normalizedRestriction]
  exact (isProbabilityWeight_normalizedRestriction hμ C hC).pushWeight Subtype.val

theorem lawDistance_conditionedOn {μ : V → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (C : Finset V) (hC : 0 < mass μ C) :
    lawDistance μ (conditionedOn μ C) = 2 * mass μ Cᶜ := by
  classical
  rw [lawDistance_probability_eq hμ (isProbabilityWeight_conditionedOn hμ.1 C hC)]
  have hmin : (∑ x, min (μ x) (conditionedOn μ C x)) = mass μ C := by
    calc
      _ = ∑ x, if x ∈ C then μ x else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ C
        · have hle : μ x ≤ μ x / mass μ C := by
            apply (le_div_iff₀ hC).mpr
            exact mul_le_of_le_one_right (hμ.1 x) (mass_le_one hμ C)
          simp only [conditionedOn, hx, ite_true, min_eq_left hle]
        · simp only [conditionedOn, hx, ite_false, min_eq_right (hμ.1 x)]
      _ = mass μ C := by simp only [Finset.sum_ite_mem, Finset.univ_inter, mass]
  rw [hmin, mass_compl_eq_one_sub hμ]

theorem mean_fin_two_pair (μ : V → ℝ) (F : V → V → ℝ) :
    mean (piWeight (fun _ : Fin 2 => μ)) (fun x => F (x 0) (x 1)) =
      ∑ x, ∑ y, μ x * μ y * F x y := by
  rw [mean, ← (finTwoArrowEquiv V).symm.sum_comp]
  simp only [finTwoArrowEquiv_symm_apply, piWeight, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fintype.sum_prod_type]

omit [Fintype V] in
theorem normalized_pair_mean_mul_mass_sq (μ : V → ℝ) (C : Finset V)
    (hC : mass μ C ≠ 0) (F : V → V → ℝ) :
    mass μ C ^ 2 * mean (piWeight (fun _ : Fin 2 => normalizedRestriction μ C))
      (fun x => F (x 0).val (x 1).val) =
      ∑ x ∈ C, ∑ y ∈ C, μ x * μ y * F x y := by
  rw [mean_fin_two_pair _ (fun x y : C => F x.val y.val)]
  have he : (∑ x : C, ∑ y : C, μ x.val * μ y.val * F x.val y.val) =
      ∑ x ∈ C, ∑ y ∈ C, μ x * μ y * F x y := by
    rw [Finset.sum_coe_sort C (fun x : V => ∑ y : C, μ x * μ y.val * F x y.val)]
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_coe_sort C (fun y => μ x * μ y * F x y)
  rw [← he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [normalizedRestriction]
  field_simp

end SingletonTransfer.WeightedKernel
