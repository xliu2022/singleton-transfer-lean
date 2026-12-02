module

public import SingletonTransfer.Palette.RandomHom
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Exact probabilities of one or two color collisions

These are identities for the actual finite independent product weights.
Two equality events sharing one coordinate have mass `sum mu^3`; events on
four distinct coordinates have mass `(sum mu^2)^2`.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u v
variable {I : Type u} {V : Type v} [Fintype I] [DecidableEq I] [Fintype V]

/-- The probability of equality at two specified positions. -/
noncomputable def pairEqualityMass (μ : V → ℝ) (i j : I) : ℝ :=
  ∑ t : I → V, if t i = t j then ∏ r, μ (t r) else 0

/-- The probability that both specified pairs collide. -/
noncomputable def pairEqualityIntersectionMass (μ : V → ℝ) (i j a b : I) : ℝ :=
  ∑ t : I → V, if t i = t j ∧ t a = t b then ∏ r, μ (t r) else 0

theorem pairEqualityMass_comm (μ : V → ℝ) (i j : I) :
    pairEqualityMass μ i j = pairEqualityMass μ j i := by
  simp only [pairEqualityMass, eq_comm]

theorem pairEqualityIntersectionMass_comm (μ : V → ℝ) (i j a b : I) :
    pairEqualityIntersectionMass μ i j a b = pairEqualityIntersectionMass μ a b i j := by
  simp only [pairEqualityIntersectionMass, and_comm]

theorem pairEqualityIntersectionMass_swap_left (μ : V → ℝ) (i j a b : I) :
    pairEqualityIntersectionMass μ i j a b = pairEqualityIntersectionMass μ j i a b := by
  unfold pairEqualityIntersectionMass
  apply Finset.sum_congr rfl
  intro t _
  rw [eq_comm (a := t i)]

theorem pairEqualityIntersectionMass_swap_right (μ : V → ℝ) (i j a b : I) :
    pairEqualityIntersectionMass μ i j a b = pairEqualityIntersectionMass μ i j b a := by
  unfold pairEqualityIntersectionMass
  apply Finset.sum_congr rfl
  intro t _
  rw [eq_comm (a := t a)]

omit [Fintype I] [DecidableEq I] in
private theorem sum_fun_fin_succ {n : ℕ} (g : (Fin (n + 1) → V) → ℝ) :
    (∑ t, g t) = ∑ x : V, ∑ t : Fin n → V, g (Fin.cons x t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => V)).sum_comp g,
    Fintype.sum_prod_type]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype V] in
@[simp] private theorem cons_two_three (x : V) (t : Fin 2 → V) :
    (Fin.cons x t : Fin 3 → V) 2 = t 1 := rfl

omit [Fintype I] [DecidableEq I] [Fintype V] in
@[simp] private theorem cons_two_four (x : V) (t : Fin 3 → V) :
    (Fin.cons x t : Fin 4 → V) 2 = t 1 := rfl

omit [Fintype I] [DecidableEq I] [Fintype V] in
@[simp] private theorem cons_three_four (x : V) (t : Fin 3 → V) :
    (Fin.cons x t : Fin 4 → V) 3 = t 2 := rfl

omit [Fintype I] [DecidableEq I] in
private theorem pair_fin_two (μ : V → ℝ) :
    (∑ t : Fin 2 → V, if t 0 = t 1 then ∏ r, μ (t r) else 0) =
      ∑ x, μ x ^ 2 := by
  classical
  simp [sum_fun_fin_succ, Fin.prod_univ_succ, pow_two]

omit [Fintype I] [DecidableEq I] in
private theorem shared_fin_three (μ : V → ℝ) :
    (∑ t : Fin 3 → V, if t 0 = t 1 ∧ t 0 = t 2 then ∏ r, μ (t r) else 0) =
      ∑ x, μ x ^ 3 := by
  classical
  simp [sum_fun_fin_succ, Fin.prod_univ_succ, ite_and, pow_succ, mul_assoc]

omit [Fintype I] [DecidableEq I] in
private theorem disjoint_fin_four (μ : V → ℝ) :
    (∑ t : Fin 4 → V, if t 0 = t 1 ∧ t 2 = t 3 then ∏ r, μ (t r) else 0) =
      (∑ x, μ x ^ 2) ^ 2 := by
  classical
  simp only [sum_fun_fin_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.cons_one, cons_two_three, cons_two_four, cons_three_four, Fin.prod_univ_zero, mul_one, Fintype.sum_unique]
  simp only [ite_and, Fintype.sum_ite_eq, Finset.sum_const_zero,
    Finset.sum_ite_irrel]
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Distinct coordinates coincide with probability equal to the second moment. -/
theorem pairEqualityMass_eq {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (i j : I) (hij : i ≠ j) :
    pairEqualityMass μ i j = ∑ x, μ x ^ 2 := by
  classical
  let e : Fin 2 → I := ![i, j]
  have he : Function.Injective e := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [e]
  have h := sum_injective_restriction_weight hμ e he
    (fun t => if t 0 = t 1 then 1 else 0)
  have h' : pairEqualityMass μ i j =
      ∑ t : Fin 2 → V, if t 0 = t 1 then ∏ r, μ (t r) else 0 := by
    simpa [pairEqualityMass, e, ite_mul] using h
  exact h'.trans (pair_fin_two μ)

/-- Two pairs with exactly one common position have the third color moment. -/
theorem pairEqualityIntersectionMass_shared {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (i j a : I) (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a) :
    pairEqualityIntersectionMass μ i j i a = ∑ x, μ x ^ 3 := by
  classical
  let e : Fin 3 → I := ![i, j, a]
  have he : Function.Injective e := by
    intro b c h
    fin_cases b <;> fin_cases c <;> simp_all [e]
  have h := sum_injective_restriction_weight hμ e he
    (fun t => if t 0 = t 1 ∧ t 0 = t 2 then 1 else 0)
  dsimp [e, Function.comp_def] at h
  have h' : pairEqualityIntersectionMass μ i j i a =
      ∑ t : Fin 3 → V, if t 0 = t 1 ∧ t 0 = t 2 then ∏ r, μ (t r) else 0 := by
    calc
      pairEqualityIntersectionMass μ i j i a =
          ∑ t : I → V, (if t i = t j ∧ t i = t a then 1 else 0) * ∏ r, μ (t r) := by
        unfold pairEqualityIntersectionMass
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t i = t j ∧ t i = t a <;> simp [ht]
      _ = ∑ t : Fin 3 → V,
          (if t 0 = t 1 ∧ t 0 = t 2 then 1 else 0) * ∏ r, μ (t r) := h
      _ = _ := by simp only [ite_mul, one_mul, zero_mul]
  exact h'.trans (shared_fin_three μ)

/-- Disjoint pairs give the product of their two collision probabilities. -/
theorem pairEqualityIntersectionMass_disjoint {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (i j a b : I) (hij : i ≠ j) (hia : i ≠ a) (hib : i ≠ b)
    (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) :
    pairEqualityIntersectionMass μ i j a b = (∑ x, μ x ^ 2) ^ 2 := by
  classical
  let e : Fin 4 → I := ![i, j, a, b]
  have he : Function.Injective e := by
    intro c d h
    fin_cases c <;> fin_cases d <;> simp_all [e]
  have h := sum_injective_restriction_weight hμ e he
    (fun t => if t 0 = t 1 ∧ t 2 = t 3 then 1 else 0)
  dsimp [e, Function.comp_def] at h
  have h' : pairEqualityIntersectionMass μ i j a b =
      ∑ t : Fin 4 → V, if t 0 = t 1 ∧ t 2 = t 3 then ∏ r, μ (t r) else 0 := by
    calc
      pairEqualityIntersectionMass μ i j a b =
          ∑ t : I → V, (if t i = t j ∧ t a = t b then 1 else 0) * ∏ r, μ (t r) := by
        unfold pairEqualityIntersectionMass
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t i = t j ∧ t a = t b <;> simp [ht]
      _ = ∑ t : Fin 4 → V,
          (if t 0 = t 1 ∧ t 2 = t 3 then 1 else 0) * ∏ r, μ (t r) := h
      _ = _ := by simp only [ite_mul, one_mul, zero_mul]
  exact h'.trans (disjoint_fin_four μ)

end SingletonTransfer.Palette
