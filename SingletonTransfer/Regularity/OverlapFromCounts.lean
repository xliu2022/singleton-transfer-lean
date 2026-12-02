module

public import SingletonTransfer.Regularity.UnionAmplification

/-!
# Overlap estimates from local and doubled counts

A three-quarter lower estimate for the local ambient domain and a
five-quarter upper estimate for the doubled count give the second moment
needed by union amplification. The sums include equal outside labels.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open Reduced.Sampling

universe u v

variable {X : Type u} [DecidableEq X] {B : Type v} [Fintype B] [Nonempty B]

/-- The exact squared normalizer converts the two relative count bounds
to an overlap factor of `5/3`. -/
theorem average_pair_intersection_le_five_thirds_of_counts
    (A : B → Finset X) (Ω : Finset X) {α μ N : ℝ}
    (hlower : (3 / 4 : ℝ) * α * N ≤ Ω.card)
    (hupper : (∑ b, ∑ c, ((A b ∩ A c).card : ℝ)) ≤
      (5 / 4 : ℝ) * α * μ ^ 2 * N * (Fintype.card B : ℝ) ^ 2) :
    average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))) ≤
      (5 / 3 : ℝ) * μ ^ 2 * (Ω.card : ℝ) := by
  rw [UnionAmplification.average_pair_intersection_eq_div_card_sq]
  have hM : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have hl := mul_le_mul_of_nonneg_left hlower (sq_nonneg μ)
  apply (div_le_iff₀ (sq_pos_of_pos hM)).mpr
  have hb : (5 / 4 : ℝ) * α * μ ^ 2 * N ≤
      (5 / 3 : ℝ) * μ ^ 2 * (Ω.card : ℝ) := by nlinarith only [hl]
  exact hupper.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

/-- The convenient factor `2` follows without any lower density loss. -/
theorem average_pair_intersection_le_two_of_counts
    (A : B → Finset X) (Ω : Finset X) {α μ N : ℝ}
    (hlower : (3 / 4 : ℝ) * α * N ≤ Ω.card)
    (hupper : (∑ b, ∑ c, ((A b ∩ A c).card : ℝ)) ≤
      (5 / 4 : ℝ) * α * μ ^ 2 * N * (Fintype.card B : ℝ) ^ 2) :
    average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))) ≤
      2 * μ ^ 2 * (Ω.card : ℝ) := by
  apply (average_pair_intersection_le_five_thirds_of_counts A Ω hlower hupper).trans
  nlinarith only [mul_nonneg (sq_nonneg μ) (Nat.cast_nonneg Ω.card : (0 : ℝ) ≤ _)]

end SingletonTransfer.Regularity
