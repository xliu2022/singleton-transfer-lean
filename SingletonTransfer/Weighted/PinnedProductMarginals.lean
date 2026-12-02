module

public import SingletonTransfer.Weighted.PinnedProductSampling

/-!
# Dimension-free perturbation of the actual pinned product marginals

All excluded values together number exactly `k`. Thus every pinned point
differs from the uniform law on its prescribed section by at most `2k/n`,
even when the product has arbitrarily many factors.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PinnedProduct

open Finset WeightedKernel Reduced.Sampling PrescribedInjection
open scoped BigOperators

universe u v

variable {k : ℕ} {I : Type u} {X : Type v}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

omit [Fintype I] in
theorem coordinate_distance (pins : Fin k ↪ I × X) (horder : k ≤ Fintype.card X)
    (p : Fin k) (i : I) :
    lawDistance (marginal (values pins i) p)
      (fixedFactors (uniformWeight X) (pins p).1 (pins p).2 i) ≤
        2 * (((positions pins i).card : ℝ) / Fintype.card X) := by
  by_cases hi : i = (pins p).1
  · subst i
    have hp : p ∈ positions pins (pins p).1 := (mem_positions pins _ p).mpr rfl
    rw [marginal_fixed (values pins (pins p).1) (by simpa using horder) ⟨p, hp⟩]
    have href : fixedFactors (uniformWeight X) (pins p).1 (pins p).2 (pins p).1 =
        pointWeight (pins p).2 := by simp [fixedFactors]
    rw [href]
    have heq : values pins (pins p).1 ⟨p, hp⟩ = (pins p).2 := rfl
    rw [heq]
    simp only [lawDistance, sub_self, abs_zero, sum_const_zero]
    positivity
  · have hp : p ∉ positions pins i := by simpa only [mem_positions, eq_comm] using hi
    rw [fixedFactors, ite_eq_right hi]
    exact marginal_free_distance (values pins i) (by simpa using horder) ⟨p, hp⟩

theorem point_law_distance (pins : Fin k ↪ I × X) (horder : k ≤ Fintype.card X)
    (p : Fin k) :
    lawDistance (piWeight (fun i => marginal (values pins i) p))
      (piWeight (fixedFactors (uniformWeight X) (pins p).1 (pins p).2)) ≤
        2 * (k : ℝ) / Fintype.card X := by
  let : Nonempty X := ⟨(pins p).2⟩
  have href (i : I) : Palette.IsProbabilityWeight
      (fixedFactors (uniformWeight X) (pins p).1 (pins p).2 i) := by
    unfold fixedFactors
    split_ifs
    · exact isProbabilityWeight_pointWeight _
    · exact isProbabilityWeight_uniformWeight
  calc
    _ ≤ ∑ i, lawDistance (marginal (values pins i) p)
          (fixedFactors (uniformWeight X) (pins p).1 (pins p).2 i) :=
      lawDistance_pi_le (fun i => marginal_probability _ (by simpa using horder) p) href
    _ ≤ ∑ i, 2 * (((positions pins i).card : ℝ) / Fintype.card X) :=
      sum_le_sum fun i _ => coordinate_distance pins horder p i
    _ = _ := by
      simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul, ← mul_sum,
        ← Nat.cast_sum, sum_card_positions]

theorem mean_point_sub_section_abs_le (pins : Fin k ↪ I × X)
    (horder : k ≤ Fintype.card X) (p : Fin k)
    (f : (I → X) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |mean (weight pins) (fun a => f (point pins a p)) -
        coordinateMean (fun _ : I => uniformWeight X) f (pins p).1 (pins p).2| ≤
      2 * (k : ℝ) / Fintype.card X := by
  let : Nonempty X := ⟨(pins p).2⟩
  rw [mean_point, ← mean_fixedFactors isProbabilityWeight_uniformWeight]
  exact (abs_mean_sub_le_lawDistance _ _ f (fun x => by
    rw [abs_of_nonneg (hf0 x)]; exact hf1 x)).trans (point_law_distance pins horder p)

theorem mean_point_ge_section_sub (pins : Fin k ↪ I × X)
    (horder : k ≤ Fintype.card X) (p : Fin k)
    (f : (I → X) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) {τ : ℝ}
    (hheavy : τ ≤ coordinateMean (fun _ : I => uniformWeight X) f (pins p).1 (pins p).2) :
    τ - 2 * (k : ℝ) / Fintype.card X ≤ mean (weight pins) (fun a => f (point pins a p)) := by
  have h := (abs_le.mp (mean_point_sub_section_abs_le pins horder p f hf0 hf1)).1
  linarith

end SingletonTransfer.PinnedProduct
