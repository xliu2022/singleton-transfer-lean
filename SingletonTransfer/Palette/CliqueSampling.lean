module

public import SingletonTransfer.Palette.Cliques
public import SingletonTransfer.Palette.ConditionalSampling
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Sampling complete cliques with a prescribed color

The union bound ranges over the actual injections of k positions into n
positions, whose number is k! * choose(n,k). Averaging the distinguished
position counts each conditional degree once; permutation symmetry then
returns the same bound for each individual distinguished position.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

attribute [local instance] Classical.propDecidable

universe v
variable {k n : ℕ} {V : Type v} [Fintype V]

theorem clique_failure_le_sum (P : Palette k V) {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) (j : Fin n) (x : V) :
    1 - fixedSuccess μ (completeTuples P n) j x ≤
      ∑ e : Fin k ↪ Fin n, fixedFailure P μ e j x := by
  classical
  let C := completeTuples P n
  let b (t : Fin n → V) (e : Fin k ↪ Fin n) : ℝ :=
    fixedWeight μ j x t * (if t ∘ e ∈ P.tuples then 0 else 1)
  have hb (t : Fin n → V) (e : Fin k ↪ Fin n) : 0 ≤ b t e := by
    apply mul_nonneg (fixedWeight_nonneg hμ.1 j x t)
    split <;> norm_num
  have hpoint (t : Fin n → V) :
      fixedWeight μ j x t * (if t ∈ C then 0 else 1) ≤ ∑ e, b t e := by
    by_cases ht : t ∈ C
    · simp only [ite_eq_left ht, mul_zero]
      exact Finset.sum_nonneg fun e _ => hb t e
    · have hn : ¬ IsCompleteTuple P t := by simpa only [C, mem_completeTuples] using ht
      obtain ⟨e, he⟩ := not_forall.mp hn
      have hs := Finset.single_le_sum (fun e _ => hb t e) (Finset.mem_univ e)
      simpa only [b, ite_eq_right ht, ite_eq_right he] using hs
  calc
    1 - fixedSuccess μ (completeTuples P n) j x =
        ∑ t, fixedWeight μ j x t * (if t ∈ C then 0 else 1) :=
      (sum_fixedWeight_mul_not_mem hμ C j x).symm
    _ ≤ ∑ t, ∑ e, b t e := Finset.sum_le_sum fun t _ => hpoint t
    _ = ∑ e, fixedFailure P μ e j x := by
      rw [Finset.sum_comm]
      rfl

/-- The exact fixed-color sampling estimate underlying clique marginals. -/
theorem fixedSuccess_completeTuples_ge (P : Palette k V) (hk : 0 < k)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) {δ : ℝ}
    (hdeg : ∀ x, 0 < μ x → (k : ℝ) * (1 - δ) ≤ totalDegree P μ x)
    (i : Fin n) (x : V) (hx : 0 < μ x) :
    1 - (k.factorial : ℝ) * (n.choose k : ℝ) * δ ≤
      fixedSuccess μ (completeTuples P n) i x := by
  classical
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hsame (j : Fin n) : fixedSuccess μ (completeTuples P n) j x =
      fixedSuccess μ (completeTuples P n) i x :=
    fixedSuccess_eq _ (completeTuples_comp P) j i x
  have hs := Finset.sum_le_sum (fun (j : Fin n) (_ : j ∈ Finset.univ) =>
    clique_failure_le_sum P hμ j x)
  simp_rw [hsame] at hs
  rw [Finset.sum_comm] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have he := Finset.sum_le_sum (fun (e : Fin k ↪ Fin n) (_ : e ∈ Finset.univ) =>
    sum_fixedFailure_positions_le P hk hμ hdeg e x hx)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  have hbound : 1 - fixedSuccess μ (completeTuples P n) i x ≤
      (Fintype.card (Fin k ↪ Fin n) : ℝ) * δ := by
    apply (mul_le_mul_iff_of_pos_left hn).mp
    nlinarith only [hs.trans he]
  have hc : (Fintype.card (Fin k ↪ Fin n) : ℝ) =
      (k.factorial : ℝ) * (n.choose k : ℝ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [hc] at hbound
  linarith

theorem fixedSuccess_completeTuples_gt (P : Palette k V) (hk : 0 < k)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) {δ : ℝ}
    (hdeg : ∀ x, 0 < μ x → (k : ℝ) * (1 - δ) ≤ totalDegree P μ x)
    (hsmall : (k.factorial : ℝ) * (n : ℝ) * (n.choose k : ℝ) * δ < 1)
    (i : Fin n) (x : V) (hx : 0 < μ x) :
    1 - 1 / (n : ℝ) < fixedSuccess μ (completeTuples P n) i x := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have herr : (k.factorial : ℝ) * (n.choose k : ℝ) * δ < 1 / (n : ℝ) := by
    apply (lt_div_iff₀ hn).mpr
    nlinarith only [hsmall]
  have hb := fixedSuccess_completeTuples_ge P hk hμ hdeg i x hx
  linarith

end SingletonTransfer.Palette
