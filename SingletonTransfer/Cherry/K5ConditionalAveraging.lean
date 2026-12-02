module

public import SingletonTransfer.Cherry.K5Averaging

/-! Conditioning a large class and selecting a common neighbourhood by finite averaging. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.K5Averaging

open Finset WeightedKernel Palette
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

theorem event_condition_lower {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    (P Q : X → Prop) {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (hP : a ≤ event μ P) (hQ : b ≤ event μ Q) :
    1 - (1-b)/a ≤ event (condition μ P) Q := by
  have ht : 0 < event μ P := ha.trans_le hP
  rw [event_condition]
  apply (le_div_iff₀ ht).mpr
  have hnonneg : 0 ≤ (1-b)/a := div_nonneg (sub_nonneg.mpr hb) ha.le
  have hmul := mul_le_mul_of_nonneg_left hP hnonneg
  rw [div_mul_cancel₀ _ ha.ne'] at hmul
  have hinter := event_and_lower hμ P Q
  nlinarith only [hmul, hinter, hQ]

theorem exists_conditioned_common {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : IsProbabilityWeight μ) (hν : IsProbabilityWeight ν)
    (C : X → Prop) (D : Y → Prop) (R : X → Y → Prop)
    (hC : 0 < event μ C) {L : ℝ}
    (hR : ∀ y, D y → L ≤ event (condition μ C) (fun x => R x y)) :
    ∃ x, C x ∧ L * event ν D ≤ event ν (fun y => D y ∧ R x y) := by
  have hcond := condition_probability hμ.1 C hC
  have hpoint (y : Y) :
      (if D y then L else 0) ≤ event (condition μ C) (fun x => D y ∧ R x y) := by
    by_cases hy : D y
    · rw [ite_eq_left hy]
      have he := event_congr (condition μ C) (P := fun x => D y ∧ R x y)
        (Q := fun x => R x y) (fun _ => and_iff_right hy)
      rw [he]
      exact hR y hy
    · simp only [hy, false_and, ite_false, event, mean, mul_zero, sum_const_zero, le_refl]
  have hmean := mean_mono hν.1 hpoint
  have hleft : mean ν (fun y => if D y then L else 0) = L * event ν D := by
    rw [event, ← mean_const_mul]
    apply congrArg (mean ν)
    funext y
    split_ifs <;> simp
  rw [hleft, ← event_swap] at hmean
  obtain ⟨x, hx, hbound⟩ := exists_pos_weight_of_le_mean hcond hmean
  exact ⟨x, condition_pos hx, hbound⟩

theorem event_pair_lower_of_rows {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : IsProbabilityWeight μ) (R : X → Y → Prop) {a : ℝ}
    (hR : ∀ x, a ≤ event ν (R x)) :
    a ≤ event (prodWeight μ ν) (fun x => R x.1 x.2) := by
  rw [event_pair]
  have h := mean_mono hμ.1 hR
  simpa only [mean_const hμ] using h

theorem event_pair_lower_of_columns {μ : X → ℝ} {ν : Y → ℝ}
    (hν : IsProbabilityWeight ν) (R : X → Y → Prop) {a : ℝ}
    (hR : ∀ y, a ≤ event μ (fun x => R x y)) :
    a ≤ event (prodWeight μ ν) (fun x => R x.1 x.2) := by
  rw [event_pair, event_swap]
  have h := mean_mono hν.1 hR
  simpa only [mean_const hν] using h

end SingletonTransfer.Cherry.K5Averaging
