module

public import SingletonTransfer.Regularity.UnarySamplingErrors
public import SingletonTransfer.Regularity.EquitableLabels
public import SingletonTransfer.Weighted.IndependentMarginals

/-! Equitable initial cells, refinement caps, and the actual mass of unusable profiles. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.UnaryPartition

open Finset WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

variable {X : Type u} [Fintype X]

theorem exists_equitable_mass_cap {q : ℕ} (hq : 0 < q) (hN : q ≤ Fintype.card X) :
    ∃ P : UnaryPartition X, P.size = q ∧ ∀ a, P.labelMass a ≤ 2 / q := by
  obtain ⟨f,hf⟩ := exists_equitable_label (X := X) hq
  refine ⟨⟨q,f⟩,rfl,?_⟩
  intro a
  rw [labelMass_eq]
  change ((labelCell f a).card : ℝ) / Fintype.card X ≤ 2 / q
  rw [hf a]
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hnR : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr (hq.trans_le hN)
  have hlow : 1 ≤ (Fintype.card X : ℝ) / q := by
    apply (le_div_iff₀ hqR).mpr
    simpa only [one_mul] using (Nat.cast_le.mpr hN : (q : ℝ) ≤ Fintype.card X)
  have hupp := (abs_le.mp (equitableTarget_abs_sub_le_one (Fintype.card X) hq a)).2
  apply (div_le_iff₀ hnR).mpr
  have he : (2 : ℝ) / q * Fintype.card X = 2 * ((Fintype.card X : ℝ) / q) := by ring
  rw [he]
  linarith

theorem Refines.labelMass_le_of_cap {P Q : UnaryPartition X} (hQP : Q.Refines P)
    {B : ℝ} (hB : 0 ≤ B) (hP : ∀ a, P.labelMass a ≤ B) (a : Fin Q.size) :
    Q.labelMass a ≤ B := by
  classical
  by_cases ha : (labelCell Q.label a).Nonempty
  · obtain ⟨x,hx⟩ := ha
    have hsub : labelCell Q.label a ⊆ labelCell P.label (P.label x) := by
      intro y hy
      apply (mem_labelCell _ _ _).mpr
      exact hQP ((mem_labelCell _ _ _).mp hy |>.trans ((mem_labelCell _ _ _).mp hx).symm)
    calc
      Q.labelMass a ≤ P.labelMass (P.label x) := by
        rw [labelMass_eq, labelMass_eq]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (Nat.cast_nonneg _)
      _ ≤ B := hP _
  · rw [labelMass_eq, not_nonempty_iff_eq_empty.mp ha, card_empty, Nat.cast_zero, zero_div]
    exact hB

variable [Nonempty X] {J : Type v} [Fintype J] [DecidableEq J]

theorem mean_noninjective_profile_le (P : UnaryPartition X) {B : ℝ}
    (hB : 0 ≤ B) (hcap : ∀ a, P.labelMass a ≤ B) :
    mean (uniformWeight (J → X))
      (fun x => if Function.Injective (P.profile J x) then (0 : ℝ) else 1) ≤
        (Fintype.card J : ℝ)^2 * B := by
  let g : (J → Fin P.size) → ℝ := fun a => if Function.Injective a then 0 else 1
  have he := mean_pi_push_uniform (fun _ : J => P.label) g
  rw [average_eq_mean] at he
  change mean (piWeight (fun _ : J => P.labelMass)) g =
    mean (uniformWeight (J → X)) (fun x => g (P.profile J x)) at he
  rw [← he]
  have h := mean_noninjective_unequal_le (fun _ : J => P.labelMass)
    (fun _ => P.isProbabilityWeight_labelMass) hB (fun _ => hcap)
  convert h using 1
  congr 1
  funext a
  by_cases ha : Function.Injective a <;> simp only [g, ha, ite_true, ite_false]

theorem mean_small_profile_le (P : UnaryPartition X) {κ : ℝ} (hκ : 0 ≤ κ) :
    mean (uniformWeight (J → X))
      (fun x => if ∃ i, P.labelMass (P.label (x i)) < κ then (1 : ℝ) else 0) ≤
        (Fintype.card J : ℝ) * P.size * κ := by
  have hpoint (x : J → X) :
      (if ∃ i, P.labelMass (P.label (x i)) < κ then (1 : ℝ) else 0) ≤
        ∑ i, P.smallCellValue κ (x i) := by
    by_cases hx : ∃ i, P.labelMass (P.label (x i)) < κ
    · rw [ite_eq_left hx]
      obtain ⟨i,hi⟩ := hx
      have hs := single_le_sum (fun j _ => P.smallCellValue_nonneg κ (x j)) (mem_univ i)
      simpa only [smallCellValue, ite_eq_left hi] using hs
    · rw [ite_eq_right hx]
      exact sum_nonneg fun i _ => P.smallCellValue_nonneg κ (x i)
  have hcoordinate (i : J) :
      mean (uniformWeight (J → X)) (fun x => P.smallCellValue κ (x i)) ≤ P.size * κ := by
    have he := mean_coordinate_lift (fun _ : J => isProbabilityWeight_uniformWeight (V := X))
      i (P.smallCellValue κ)
    rw [pi_uniformWeight] at he
    rw [he]
    exact P.mean_smallCellValue_le hκ
  calc
    _ ≤ mean (uniformWeight (J → X)) (fun x => ∑ i, P.smallCellValue κ (x i)) :=
      mean_mono isProbabilityWeight_uniformWeight.1 hpoint
    _ = ∑ i, mean (uniformWeight (J → X)) (fun x => P.smallCellValue κ (x i)) := mean_sum _ _
    _ ≤ ∑ _i : J, (P.size : ℝ) * κ := sum_le_sum fun i _ => hcoordinate i
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end SingletonTransfer.Regularity.UnaryPartition
