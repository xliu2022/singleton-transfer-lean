module

public import SingletonTransfer.Weighted.PinnedJointMoments

/-! # Actual anchored membership mass in the experiment with prescribed pins -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PinnedProduct

open Finset WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} {X : Type v}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def anchorEvent (pins : Fin k ↪ I × X) (R : Finset (Fin k))
    (A : Fin k → Finset (I → X)) : Finset (Tail pins R) :=
  univ.filter (fun b => ∀ p : R, readTailPoint pins R b p ∈ A p.val)

@[simp] theorem mem_anchorEvent (pins : Fin k ↪ I × X) (R : Finset (Fin k))
    (A : Fin k → Finset (I → X)) (b : Tail pins R) :
    b ∈ anchorEvent pins R A ↔ ∀ p : R, readTailPoint pins R b p ∈ A p.val := by
  simp only [anchorEvent, mem_filter, mem_univ, true_and]

theorem indicator_anchorEvent (pins : Fin k ↪ I × X) (R : Finset (Fin k))
    (A : Fin k → Finset (I → X)) (b : Tail pins R) :
    indicator (anchorEvent pins R A) b = tailValue pins R (fun p => indicator (A p)) b := by
  by_cases h : ∀ p : R, readTailPoint pins R b p ∈ A p.val
  · rw [indicator, ite_eq_left ((mem_anchorEvent pins R A b).mpr h)]
    symm
    exact Finset.prod_eq_one (fun p _ => by
      exact ite_eq_left (h p))
  · rw [indicator, ite_eq_right (fun hb => h ((mem_anchorEvent pins R A b).mp hb))]
    obtain ⟨p, hp⟩ := not_forall.mp h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by
      exact ite_eq_right hp)

theorem mass_anchorEvent_eq_jointMean (pins : Fin k ↪ I × X) (horder : k ≤ Fintype.card X)
    (R : Finset (Fin k)) (A : Fin k → Finset (I → X)) :
    mass (tailWeight pins R) (anchorEvent pins R A) =
      jointMean pins R (fun p => indicator (A p)) := by
  rw [← mean_indicator]
  change mean (tailWeight pins R) (fun b => indicator (anchorEvent pins R A) b) = _
  simp_rw [indicator_anchorEvent]
  rw [← mean_sampledTail pins horder R]
  simp only [tailValue_sampledTail, jointMean]

theorem anchorEvent_mass_lower (pins : Fin k ↪ I × X) (hn : 0 < Fintype.card X)
    (hnk : 4 * k ≤ Fintype.card X) (R : Finset (Fin k))
    (A : Fin k → Finset (I → X)) {τ : ℝ}
    (hτ : 0 ≤ τ - 2 * (k : ℝ) / Fintype.card X)
    (hheavy : ∀ p ∈ R, τ ≤ coordinateMean (fun _ : I => uniformWeight X)
      (indicator (A p)) (pins p).1 (pins p).2) :
    (τ - 2 * (k : ℝ) / Fintype.card X) ^ R.card -
        (R.card : ℝ) * (2 * (k : ℝ) / Fintype.card X) ≤
      mass (tailWeight pins R) (anchorEvent pins R A) := by
  have horder : k ≤ Fintype.card X := by omega
  have hf0 (p : Fin k) (x : I → X) : 0 ≤ indicator (A p) x := by
    unfold indicator; split_ifs <;> norm_num
  have hf1 (p : Fin k) (x : I → X) : indicator (A p) x ≤ 1 := by
    unfold indicator; split_ifs <;> norm_num
  have hmean (p : Fin k) (hp : p ∈ R) :
      τ - 2 * (k : ℝ) / Fintype.card X ≤
        mean (weight pins) (fun a => indicator (A p) (point pins a p)) :=
    mean_point_ge_section_sub pins horder p _ (hf0 p) (hf1 p) (hheavy p hp)
  have hprod : (τ - 2 * (k : ℝ) / Fintype.card X) ^ R.card ≤
      ∏ p ∈ R, mean (weight pins) (fun a => indicator (A p) (point pins a p)) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hτ) hmean
  have hmoment := (abs_le.mp (jointMean_product_abs_le pins hn hnk R
    (fun p => indicator (A p)) hf0 hf1)).1
  rw [mass_anchorEvent_eq_jointMean pins horder]
  linarith

end SingletonTransfer.PinnedProduct
