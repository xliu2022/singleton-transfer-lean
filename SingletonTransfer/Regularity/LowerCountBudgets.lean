module

public import SingletonTransfer.Regularity.LowerDomainCounts

/-!
# One lower tolerance for ordinary and doubled counts

After the lower densities have been specified, the square of their full
product is a positive common budget for all local and doubled complexes.
The tolerance below depends only on that product and the finite number of
lower faces, before any vertex classes or actual relations are chosen.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators

universe u

/-- A common positive tolerance pays every count with at most twice the
given number of lower constraints. The empty pattern is included. -/
theorem exists_uniform_lower_counting_tolerance (n : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, m ≤ 2 * n →
      (m : ℝ) * η ≤ (1 / 4 : ℝ) * p ^ 2 := by
  let η : ℝ := p ^ 2 / (4 * (2 * (n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hden : 0 < 4 * (2 * (n : ℝ) + 1) := by positivity
  have hη : 0 < η := div_pos (sq_pos_of_pos hp) hden
  refine ⟨η, hη, fun m hm => ?_⟩
  have hmR : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm
  calc
    (m : ℝ) * η ≤ (2 * (n : ℝ) + 1) * η :=
      mul_le_mul_of_nonneg_right (by linarith) hη.le
    _ = (1 / 4 : ℝ) * p ^ 2 := by
      dsimp [η]
      field_simp

variable {J : Type u}

/-- The square of the full density product is below every subproduct. -/
theorem density_product_sq_le_subproduct (H S : Finset J) (d : J → ℝ)
    (hSH : S ⊆ H) (hd : ∀ j ∈ H, d j ∈ Set.Icc (0 : ℝ) 1) :
    (∏ j ∈ H, d j) ^ 2 ≤ ∏ j ∈ S, d j := by
  have hp0 : 0 ≤ ∏ j ∈ H, d j := Finset.prod_nonneg fun j hj => (hd j hj).1
  have hp1 : (∏ j ∈ H, d j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj => (hd j hj).1) (fun j hj => (hd j hj).2)
  have hpS : (∏ j ∈ H, d j) ≤ ∏ j ∈ S, d j :=
    Finset.prod_le_prod_of_subset_of_le_one₀ hSH
      (fun j hj => (hd j hj).1) (fun j hj _ => (hd j hj).2)
  nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr hp1), hpS]

/-- Repeating precisely the constraints outside a shared face cannot
make the doubled product smaller than the square of the original one. -/
theorem density_product_sq_le_doubled_product {α μ : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (α * μ) ^ 2 ≤ α * μ ^ 2 := by
  have hsq : α ^ 2 ≤ α := by
    nlinarith only [mul_nonneg hα.1 (sub_nonneg.mpr hα.2)]
  have h := mul_le_mul_of_nonneg_right hsq (sq_nonneg μ)
  nlinarith only [h]

end SingletonTransfer.Regularity.PartiteComplex
