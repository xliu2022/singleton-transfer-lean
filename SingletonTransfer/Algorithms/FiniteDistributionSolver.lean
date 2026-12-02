module

public import SingletonTransfer.Algorithms.RationalLinearSolver

/-! # Exact executable feasibility and rational witnesses for finite probability laws -/

@[expose] public section

namespace SingletonTransfer.RationalLinearProgram

open Finset
open scoped BigOperators

def equalitySystem {m n : ℕ} (a : Fin m → Fin n → ℚ) (b : Fin m → ℚ) : System n :=
  ofMatrix a b ++ ofMatrix (fun i j => -a i j) (fun i => -b i)

theorem holds_append_iff {K : Type*} [Field K] [LinearOrder K]
    {n : ℕ} (S T : System n) (x : Fin n → K) :
    Holds (S ++ T) x ↔ Holds S x ∧ Holds T x := by
  simp only [Holds, List.forall_mem_append]

theorem holds_equalitySystem_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m n : ℕ} (a : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (x : Fin n → K) :
    Holds (equalitySystem a b) x ↔ ∀ i, (∑ j, (a i j : K) * x j) = (b i : K) := by
  rw [equalitySystem, holds_append_iff, holds_ofMatrix_iff, holds_ofMatrix_iff]
  simp only [Rat.cast_neg, neg_mul, sum_neg_distrib, neg_le_neg_iff]
  constructor
  · rintro ⟨hu, hl⟩ i
    exact le_antisymm (hu i) (hl i)
  · intro h
    exact ⟨fun i => (h i).le, fun i => (h i).ge⟩

def nonnegativeSystem (n : ℕ) : System n :=
  ofMatrix (fun i j : Fin n => if j = i then -1 else 0) (fun _ => 0)

theorem holds_nonnegativeSystem_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (x : Fin n → K) : Holds (nonnegativeSystem n) x ↔ ∀ i, 0 ≤ x i := by
  rw [nonnegativeSystem, holds_ofMatrix_iff]
  have he (i : Fin n) : (∑ j, ((↑(if j = i then (-1 : ℚ) else 0)) : K) * x j) = -x i := by
    have hp (j : Fin n) : ((↑(if j = i then (-1 : ℚ) else 0)) : K) * x j =
        if j = i then -x j else 0 := by
      by_cases h : j = i <;> simp [h]
    simp only [hp, sum_ite_eq', mem_univ, ite_true]
  simp only [he, Rat.cast_zero, neg_nonpos]

def supportSystem {n : ℕ} (S : Finset (Fin n)) : System n :=
  equalitySystem (fun i j : Fin n => if i ∈ S then 0 else if j = i then 1 else 0) (fun _ => 0)

theorem holds_supportSystem_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (S : Finset (Fin n)) (x : Fin n → K) :
    Holds (supportSystem S) x ↔ ∀ i, i ∉ S → x i = 0 := by
  rw [supportSystem, holds_equalitySystem_iff]
  have he (i : Fin n) : (∑ j, ((↑(if j = i then (1 : ℚ) else 0)) : K) * x j) = x i := by
    have hp (j : Fin n) : ((↑(if j = i then (1 : ℚ) else 0)) : K) * x j =
        if j = i then x j else 0 := by
      by_cases h : j = i <;> simp [h]
    simp only [hp, sum_ite_eq', mem_univ, ite_true]
  constructor
  · intro h i hi
    simpa only [ite_eq_right hi, Rat.cast_zero, he] using h i
  · intro h i
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi, Rat.cast_zero, zero_mul, sum_const_zero]
    · simpa only [ite_eq_right hi, Rat.cast_zero, he] using h i hi

def distributionSystem {m n : ℕ} (S : Finset (Fin n))
    (a : Fin m → Fin n → ℚ) (b : Fin m → ℚ) : System n :=
  nonnegativeSystem n ++ supportSystem S ++
    equalitySystem (fun _ : Fin 1 => fun _ : Fin n => 1) (fun _ => 1) ++ equalitySystem a b

theorem holds_distributionSystem_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m n : ℕ} (S : Finset (Fin n)) (a : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (x : Fin n → K) :
    Holds (distributionSystem S a b) x ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, i ∉ S → x i = 0) ∧ (∑ i, x i) = 1 ∧
      ∀ i, (∑ j, (a i j : K) * x j) = (b i : K) := by
  simp only [distributionSystem, holds_append_iff, holds_nonnegativeSystem_iff,
    holds_supportSystem_iff, holds_equalitySystem_iff, Rat.cast_one, one_mul,
    forall_const, and_assoc]

def solveDistribution {m n : ℕ} (S : Finset (Fin n))
    (a : Fin m → Fin n → ℚ) (b : Fin m → ℚ) : Option (Fin n → ℚ) :=
  solve (distributionSystem S a b)

theorem solveDistribution_isSome_iff {m n : ℕ} (S : Finset (Fin n))
    (a : Fin m → Fin n → ℚ) (b : Fin m → ℚ) :
    (solveDistribution S a b).isSome = true ↔
      ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, i ∉ S → x i = 0) ∧ (∑ i, x i) = 1 ∧
        ∀ i, (∑ j, (a i j : ℝ) * x j) = (b i : ℝ) := by
  rw [solveDistribution, solve_isSome_iff]
  exact exists_congr (holds_distributionSystem_iff S a b)

theorem solveDistribution_some_spec {m n : ℕ} (S : Finset (Fin n))
    (a : Fin m → Fin n → ℚ) (b : Fin m → ℚ) {x : Fin n → ℚ}
    (h : solveDistribution S a b = some x) :
    (∀ i, 0 ≤ x i) ∧ (∀ i, i ∉ S → x i = 0) ∧ (∑ i, x i) = 1 ∧
      ∀ i, (∑ j, a i j * x j) = b i :=
  (holds_distributionSystem_iff S a b x).mp (solve_some_spec (distributionSystem S a b) h)

end SingletonTransfer.RationalLinearProgram
