module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

noncomputable section
namespace SingletonTransfer.SamplingProbability
open Finset
open scoped BigOperators
universe u v

section FiniteCounting
variable {A : Type u} {B : Type v} [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

/-- A finite uniform probability, expressed directly as a ratio of cardinalities. -/
def finiteProb (P : A → Prop) [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / Fintype.card A

omit [DecidableEq A] in
theorem finiteProb_nonneg (P : A → Prop) [DecidablePred P] : 0 ≤ finiteProb P := by
  unfold finiteProb
  positivity

omit [DecidableEq A] in
theorem finiteProb_le_one (P : A → Prop) [DecidablePred P] : finiteProb P ≤ 1 := by
  unfold finiteProb
  apply div_le_one_of_le₀
  · exact_mod_cast Finset.card_le_univ (Finset.univ.filter P)
  · positivity

omit [DecidableEq A] in
theorem finiteProb_mono {P Q : A → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x → Q x) : finiteProb P ≤ finiteProb Q := by
  unfold finiteProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (by intro x hx; simpa using h x (Finset.mem_filter.mp hx).2)

omit [DecidableEq A] [DecidableEq B] in
theorem finiteProb_equiv (e : A ≃ B) (P : B → Prop) [DecidablePred P] :
    finiteProb (fun x => P (e x)) = finiteProb P := by
  have hc : (Finset.univ.filter (fun x => P (e x))).card =
      (Finset.univ.filter P).card := by
    apply Finset.card_bij (fun x _ => e x)
    · intro x hx; simpa using (Finset.mem_filter.mp hx).2
    · intro x _ y _ he; exact e.injective he
    · intro y hy
      exact ⟨e.symm y, by simpa using (Finset.mem_filter.mp hy).2, e.apply_symm_apply y⟩
  simp only [finiteProb,hc,Fintype.card_congr e]

omit [DecidableEq A] [DecidableEq B] in
theorem finiteProb_prod_le [Nonempty A] [Nonempty B]
    (P : A → B → Prop) [DecidableRel P] {c : ℝ}
    (h : ∀ a, finiteProb (P a) ≤ c) :
    finiteProb (fun x : A × B => P x.1 x.2) ≤ c := by
  have ha : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hb : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (Finset.univ.filter (fun x : A × B => P x.1 x.2)).card =
      ∑ a : A, (Finset.univ.filter (P a)).card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type]
  have hi : ∀ a, ((Finset.univ.filter (P a)).card : ℝ) ≤ c * Fintype.card B := by
    intro a
    exact (div_le_iff₀ hb).mp (h a)
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset A)) (fun a _ => hi a)
  unfold finiteProb
  rw [hc,Nat.cast_sum,Fintype.card_prod,Nat.cast_mul]
  apply (div_le_iff₀ (mul_pos ha hb)).mpr
  simpa [Finset.sum_const,nsmul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using hs

omit [DecidableEq B] in
/-- The union bound in a finite uniform probability space. -/
theorem finiteProb_exists_le (P : B → A → Prop) [DecidableRel P] :
    finiteProb (fun x => ∃ i, P i x) ≤ ∑ i : B, finiteProb (P i) := by
  have hs : Finset.univ.filter (fun x => ∃ i, P i x) =
      Finset.univ.biUnion (fun i : B => Finset.univ.filter (P i)) := by
    ext x
    simp
  unfold finiteProb
  rw [hs,← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_biUnion_le

omit [DecidableEq B] in
theorem exists_avoiding [Nonempty A] (P : B → A → Prop) [DecidableRel P]
    (h : (∑ i : B, finiteProb (P i)) < 1) : ∃ x : A, ∀ i, ¬ P i x := by
  have hp := lt_of_le_of_lt (finiteProb_exists_le P) h
  by_contra hn
  push Not at hn
  have he : Finset.univ.filter (fun x : A => ∃ i, P i x) = Finset.univ := by
    ext x
    simp [hn x]
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [finiteProb,he,hcard] at hp

omit [DecidableEq B] in
/-- A common bound for all bad events suffices when their total budget is below one. -/
theorem exists_avoiding_of_bound [Nonempty A] (P : B → A → Prop) [DecidableRel P]
    {c : ℝ} (hP : ∀ i, finiteProb (P i) ≤ c)
    (h : (Fintype.card B : ℝ) * c < 1) : ∃ x : A, ∀ i, ¬ P i x := by
  apply exists_avoiding P
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun i _ => hP i)
  apply lt_of_le_of_lt hs
  simpa [Finset.sum_const,nsmul_eq_mul] using h

end FiniteCounting
end SingletonTransfer.SamplingProbability
