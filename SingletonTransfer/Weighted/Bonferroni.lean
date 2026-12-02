module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# The first two Bonferroni terms for finite weights

The intersection sum uses ordered distinct event pairs, hence its coefficient
is one half. All events and their masses are actual finite sums.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

theorem pointwise_bonferroni {I : Type u} [DecidableEq I] (T : Finset I)
    (E : I → Prop) {w : ℝ} (hw : 0 ≤ w) :
    (∑ i ∈ T, if E i then w else 0) - (1 / 2 : ℝ) *
      (∑ i ∈ T, ∑ j ∈ T, if i ≠ j ∧ E i ∧ E j then w else 0) ≤
      if ∃ i ∈ T, E i then w else 0 := by
  classical
  let S := T.filter E
  have hfirst : (∑ i ∈ T, if E i then w else 0) = (S.card : ℝ) * w := by
    rw [← Finset.sum_filter]
    simp only [S, Finset.sum_const, nsmul_eq_mul]
  have hset : (T ×ˢ T).filter
      (fun p : I × I => p.1 ≠ p.2 ∧ E p.1 ∧ E p.2) = S.offDiag := by
    ext p
    simp [S, Finset.mem_offDiag, and_assoc, and_comm, and_left_comm]
  have hsecond : (∑ i ∈ T, ∑ j ∈ T, if i ≠ j ∧ E i ∧ E j then w else 0) =
      (S.offDiag.card : ℝ) * w := by
    rw [← Finset.sum_product (f := fun p : I × I =>
      if p.1 ≠ p.2 ∧ E p.1 ∧ E p.2 then w else 0), ← Finset.sum_filter, hset]
    simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hfirst, hsecond]
  by_cases hE : ∃ i ∈ T, E i
  · rw [ite_eq_left hE]
    obtain ⟨i, hiT, hi⟩ := hE
    have hn : 0 < S.card := Finset.card_pos.mpr ⟨i, by simp [S, hiT, hi]⟩
    have hcard : S.card ≤ S.card * S.card := by
      simpa using Nat.mul_le_mul_left S.card hn
    have hcast : (S.offDiag.card : ℝ) = (S.card : ℝ) ^ 2 - S.card := by
      rw [Finset.offDiag_card, Nat.cast_sub hcard, Nat.cast_mul, pow_two]
    rw [hcast]
    have hnum : (S.card : ℝ) - (1 / 2 : ℝ) * ((S.card : ℝ)^2 - S.card) ≤ 1 := by
      by_cases h1 : S.card = 1
      · norm_num [h1]
      · have h2 : 2 ≤ S.card := by omega
        have h2r : (2 : ℝ) ≤ S.card := by exact_mod_cast h2
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ S.card - 1 by linarith)
          (show (0 : ℝ) ≤ S.card - 2 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hnum hw]
  · have hS : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      exact hE ⟨i, hi'.1, hi'.2⟩
    simp [hS, hE]

/-- Finite weighted two-term Bonferroni inequality. Normalization is unnecessary. -/
theorem twoTerm_bonferroni {I : Type u} [DecidableEq I] {Ω : Type v} [Fintype Ω]
    (T : Finset I) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (E : I → Ω → Prop) :
    (∑ i ∈ T, ∑ x, if E i x then w x else 0) - (1 / 2 : ℝ) *
      (∑ i ∈ T, ∑ j ∈ T, ∑ x, if i ≠ j ∧ E i x ∧ E j x then w x else 0) ≤
      ∑ x, if ∃ i ∈ T, E i x then w x else 0 := by
  classical
  have hp (x : Ω) := pointwise_bonferroni T (fun i => E i x) (hw x)
  have h := Finset.sum_le_sum (fun (x : Ω) (_ : x ∈ Finset.univ) => hp x)
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have hfirst : (∑ x, ∑ i ∈ T, if E i x then w x else 0) =
      ∑ i ∈ T, ∑ x, if E i x then w x else 0 := Finset.sum_comm
  have hsecond : (∑ x, ∑ i ∈ T, ∑ j ∈ T, if i ≠ j ∧ E i x ∧ E j x then w x else 0) =
      ∑ i ∈ T, ∑ j ∈ T, ∑ x, if i ≠ j ∧ E i x ∧ E j x then w x else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  rw [hfirst, hsecond] at h
  exact h

end SingletonTransfer.WeightedKernel
