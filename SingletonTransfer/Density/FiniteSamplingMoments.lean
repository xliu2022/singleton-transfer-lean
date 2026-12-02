module

public import SingletonTransfer.Density.SamplingPair
public import SingletonTransfer.Density.SamplingUnion
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Elementary moments and independence for finite uniform sampling. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.SamplingProbability

open Finset
open scoped BigOperators
universe u v w

variable {A : Type u} {B : Type v} {I : Type w}

theorem finiteProb_prod_and [Fintype A] [Fintype B]
    (P : A → Prop) (Q : B → Prop) [DecidablePred P] [DecidablePred Q] :
    finiteProb (fun z : A × B => P z.1 ∧ Q z.2) = finiteProb P * finiteProb Q := by
  classical
  have he : (univ.filter (fun z : A × B => P z.1 ∧ Q z.2)) =
      (univ.filter P) ×ˢ (univ.filter Q) := by
    ext z
    simp
  simp only [finiteProb, he, card_product, Fintype.card_prod, Nat.cast_mul]
  exact mul_div_mul_comm _ _ _ _

theorem finiteProb_prod_fst [Fintype A] [Fintype B] [Nonempty B]
    (P : A → Prop) [DecidablePred P] :
    finiteProb (fun z : A × B => P z.1) = finiteProb P := by
  have h := finiteProb_prod_and P (fun _ : B => True)
  have hb : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa [finiteProb, hb] using h

theorem finiteProb_pair_events [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] {i j : I} (hij : i ≠ j)
    (P Q : A → Prop) [DecidablePred P] [DecidablePred Q] :
    finiteProb (fun f : I → A => P (f i) ∧ Q (f j)) = finiteProb P * finiteProb Q := by
  have he := finiteProb_equiv (splitPair (V := A) hij)
    (fun z : (A × A) × (Rest i j → A) => P z.1.1 ∧ Q z.1.2)
  change finiteProb (fun f : I → A => P (f i) ∧ Q (f j)) = _ at he
  rw [he]
  exact (finiteProb_prod_fst (B := Rest i j → A)
    (fun z : A × A => P z.1 ∧ Q z.2)).trans (finiteProb_prod_and P Q)

/-- The average of an explicitly given function on a finite uniform space. -/
def finiteMean [Fintype A] (g : A → ℝ) : ℝ := (∑ x, g x) / Fintype.card A

theorem finiteMean_mono [Fintype A] {g h : A → ℝ} (hgh : ∀ x, g x ≤ h x) :
    finiteMean g ≤ finiteMean h := by
  exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ => hgh x)) (Nat.cast_nonneg _)

theorem finiteMean_indicator [Fintype A] (P : A → Prop) [DecidablePred P] :
    finiteMean (fun x => if P x then 1 else 0) = finiteProb P := by
  simp [finiteMean, finiteProb]

theorem finiteMean_count [Fintype A] [Fintype I] (P : I → A → Prop)
    [DecidableRel P] :
    finiteMean (fun x => ((univ.filter (fun i => P i x)).card : ℝ)) =
      ∑ i, finiteProb (P i) := by
  simp only [finiteMean, finiteProb, card_eq_sum_ones, Nat.cast_sum,
    sum_filter]
  rw [sum_comm, sum_div]

/-- Markov's inequality, proved directly from the finite sum. -/
theorem finiteProb_ge_le_mean_div [Fintype A] {g : A → ℝ}
    (hg : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 < t) :
    finiteProb (fun x => t ≤ g x) ≤ finiteMean g / t := by
  classical
  have hm := finiteMean_mono (g := fun x => if t ≤ g x then t else 0) (h := g)
    (fun x => by split_ifs with h; exact h; exact hg x)
  have he : finiteMean (fun x => if t ≤ g x then t else 0) =
      t * finiteProb (fun x => t ≤ g x) := by
    simp only [finiteMean, finiteProb]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    ring
  rw [he] at hm
  exact (le_div_iff₀ ht).mpr (by simpa [mul_comm] using hm)

theorem exists_not_of_finiteProb_lt_one [Fintype A] [Nonempty A]
    (P : A → Prop) [DecidablePred P] (h : finiteProb P < 1) : ∃ x, ¬P x := by
  classical
  by_contra hn
  push Not at hn
  have he : univ.filter P = (univ : Finset A) := by ext x; simp [hn x]
  have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [finiteProb, he, hc] at h

end SingletonTransfer.SamplingProbability
