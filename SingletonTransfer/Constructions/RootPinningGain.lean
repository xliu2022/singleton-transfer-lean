module

public import SingletonTransfer.Constructions.RootCoordinateCapacity

/-!
# A formal extra root creates a fixed coordinate-degree gap

If the deficient data objective lies below `1−κ`, assigning a new formal
root mass `κ/8` raises every coordinate degree above the target by at least
`κ²/16`. The constants depend only on the explicit missing-edge gap.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u
variable {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

theorem oneRoot_pin_degree_bounds {κ α : ℝ}
    (hκ : 0 < κ) (hκone : κ ≤ 1) (hα : α ≤ 1 - κ) :
    α + κ ^ 2 / 16 ≤ (1 - κ / 8) ^ 2 ∧
      α + κ ^ 2 / 16 ≤
        1 - (κ / 8) ^ 2 - (1 - (α - κ ^ 2 / 32)) * (1 - κ / 8) ^ 2 := by
  have hκ2 : κ ^ 2 ≤ κ := by nlinarith only [hκone, hκ]
  have hs : 0 ≤ 1 - κ / 8 := by linarith only [hκone]
  have hsone : 1 - κ / 8 ≤ 1 := by linarith only [hκ]
  have hs2 : (1 - κ / 8) ^ 2 ≤ 1 := pow_le_one₀ hs hsone
  have hcoef : 0 ≤ 2 * (κ / 8) - (κ / 8) ^ 2 := by
    nlinarith only [hκ2, hκ]
  have hmain := mul_le_mul_of_nonneg_right
    (show κ ≤ 1 - α by linarith only [hα]) hcoef
  have hnoise := mul_le_mul_of_nonneg_left hs2
    (show 0 ≤ κ ^ 2 / 32 by positivity)
  have hκ3 : κ ^ 3 ≤ κ ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hκone (sq_nonneg κ)]
  constructor
  · nlinarith only [hα, hκ2, hκ]
  · nlinarith only [hmain, hnoise, hκ3, sq_nonneg κ]

/-- The actual formal one-root extension has a uniform supported gap
above `α`, before any sample or ambient palette is chosen. -/
theorem CoordinateDegreeAtLeast.oneRoot_pin_gain (P : Palette 3 V)
    {ν : V → ℝ} (hν : IsProbabilityWeight ν) {κ α : ℝ}
    (hκ : 0 < κ) (hκone : κ ≤ 1) (hα : α ≤ 1 - κ)
    (hdata : P.CoordinateDegreeAtLeast ν (α - κ ^ 2 / 32)) :
    (P.rootExtension 1).CoordinateDegreeAtLeast (rootWeight 1 (κ / 8) ν)
      (α + κ ^ 2 / 16) := by
  have hs : κ / 8 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by linarith only [hκone]⟩
  have hw := isProbabilityWeight_rootWeight 1 (by decide) hs hν
  have hT : (∑ x : V, rootWeight 1 (κ / 8) ν (Sum.inl x)) = 1 - κ / 8 := by
    simp only [rootWeight, Sum.elim_inl, ← Finset.mul_sum, hν.2, mul_one]
  have hsecond : (∑ r : Fin 1, rootWeight 1 (κ / 8) ν (Sum.inr r) ^ 2) =
      (κ / 8) ^ 2 := by
    simp only [rootWeight, Sum.elim_inr, Nat.cast_one, div_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
  obtain ⟨hroot, hbound⟩ := oneRoot_pin_degree_bounds hκ hκone hα
  intro s x hx
  cases x with
  | inl x =>
    have hxν : 0 < ν x := by
      have hxne : ν x ≠ 0 := by
        intro hz
        simp only [rootWeight, Sum.elim_inl, hz, mul_zero, lt_self_iff_false] at hx
      exact lt_of_le_of_ne (hν.1 x) (Ne.symm hxne)
    have hformula := conditionalDegree_rootExtension_data P hw s x
    rw [hT, hsecond] at hformula
    change conditionalDegree (P.rootExtension 1) (rootWeight 1 (κ / 8) ν) s (Sum.inl x) =
      1 - (1 - κ / 8) ^ 2 - (κ / 8) ^ 2 +
        conditionalDegree P (fun y => (1 - κ / 8) * ν y) s x at hformula
    rw [conditionalDegree_smul] at hformula
    have hscaled := mul_le_mul_of_nonneg_left (hdata s x hxν) (sq_nonneg (1 - κ / 8))
    nlinarith only [hformula, hscaled, hbound]
  | inr r =>
    rw [conditionalDegree_rootExtension_root P hw, hsecond]
    simp only [rootWeight, Sum.elim_inr, Nat.cast_one, div_one]
    nlinarith only [hroot]

end SingletonTransfer.Palette
