module

public import SingletonTransfer.Algorithms.FiniteDistributionSolver

/-! # An executable exact-marginal test for finite sets of ordered tuples -/

@[expose] public section

namespace SingletonTransfer.UniformTupleLaw

open Finset RationalLinearProgram
open scoped BigOperators

variable {n T : ℕ}

def code (t : Fin T → Fin n) : Fin (n ^ T) := finFunctionFinEquiv t

def tuple (i : Fin (n ^ T)) : Fin T → Fin n := finFunctionFinEquiv.symm i

@[simp] theorem tuple_code (t : Fin T → Fin n) : tuple (code t) = t :=
  finFunctionFinEquiv.symm_apply_apply t

@[simp] theorem code_tuple (i : Fin (n ^ T)) : code (tuple i) = i :=
  finFunctionFinEquiv.apply_symm_apply i

def support (S : Finset (Fin T → Fin n)) : Finset (Fin (n ^ T)) :=
  S.map finFunctionFinEquiv.toEmbedding

@[simp] theorem mem_support (S : Finset (Fin T → Fin n)) (i : Fin (n ^ T)) :
    i ∈ support S ↔ tuple i ∈ S := by
  rw [support, mem_map]
  constructor
  · rintro ⟨t, ht, he⟩
    have h : t = tuple i := by
      simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, tuple] using
        congrArg finFunctionFinEquiv.symm he
    exact h ▸ ht
  · intro hi
    exact ⟨tuple i, hi, code_tuple i⟩

def coordinate (i : Fin (T * n)) : Fin T × Fin n := finProdFinEquiv.symm i

def coefficient (i : Fin (T * n)) (j : Fin (n ^ T)) : ℚ :=
  if tuple j (coordinate i).1 = (coordinate i).2 then 1 else 0

def rightHandSide (_i : Fin (T * n)) : ℚ := 1 / n

def Holds (S : Finset (Fin T → Fin n)) (ν : (Fin T → Fin n) → ℝ) : Prop :=
  (∀ t, 0 ≤ ν t) ∧ (∀ t, t ∉ S → ν t = 0) ∧ (∑ t, ν t) = 1 ∧
    ∀ d a, (∑ t, if t d = a then ν t else 0) = 1 / (n : ℝ)

theorem total_sum (x : Fin (n ^ T) → ℝ) : (∑ i, x i) = ∑ t, x (code t) := by
  symm
  apply Fintype.sum_equiv finFunctionFinEquiv
  intro t
  rfl

theorem row_sum (x : Fin (n ^ T) → ℝ) (i : Fin (T * n)) :
    (∑ j, (coefficient i j : ℝ) * x j) =
      ∑ t, if t (coordinate i).1 = (coordinate i).2 then x (code t) else 0 := by
  apply Fintype.sum_equiv finFunctionFinEquiv.symm
  intro j
  change (coefficient i j : ℝ) * x j =
    if tuple j (coordinate i).1 = (coordinate i).2 then x (code (tuple j)) else 0
  rw [code_tuple]
  by_cases h : tuple j (coordinate i).1 = (coordinate i).2 <;> simp [coefficient, h]

theorem coded_holds_iff (S : Finset (Fin T → Fin n)) (x : Fin (n ^ T) → ℝ) :
    ((∀ i, 0 ≤ x i) ∧ (∀ i, i ∉ support S → x i = 0) ∧ (∑ i, x i) = 1 ∧
      ∀ i, (∑ j, (coefficient i j : ℝ) * x j) = (rightHandSide i : ℝ)) ↔
      Holds S (fun t => x (code t)) := by
  constructor
  · rintro ⟨hpos, hsupport, htotal, hmarg⟩
    refine ⟨fun t => hpos (code t), ?_, ?_, ?_⟩
    · intro t ht
      exact hsupport (code t) (by simpa only [mem_support, tuple_code] using ht)
    · rwa [← total_sum]
    · intro d a
      have h := hmarg (finProdFinEquiv (d, a))
      rw [row_sum] at h
      simpa only [coordinate, Equiv.symm_apply_apply, rightHandSide, Rat.cast_div,
        Rat.cast_one, Rat.cast_natCast] using h
  · rintro ⟨hpos, hsupport, htotal, hmarg⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      simpa only [code_tuple] using hpos (tuple i)
    · intro i hi
      have h := hsupport (tuple i) (by simpa only [mem_support] using hi)
      simpa only [code_tuple] using h
    · rwa [total_sum]
    · intro i
      rw [row_sum]
      simpa only [rightHandSide, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
        hmarg (coordinate i).1 (coordinate i).2

def solve (S : Finset (Fin T → Fin n)) : Option (Fin (n ^ T) → ℚ) :=
  solveDistribution (support S) coefficient rightHandSide

theorem solve_isSome_iff (S : Finset (Fin T → Fin n)) :
    (solve S).isSome = true ↔ ∃ ν, Holds S ν := by
  rw [solve, solveDistribution_isSome_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun t => x (code t), (coded_holds_iff S x).mp hx⟩
  · rintro ⟨ν, hν⟩
    refine ⟨fun i => ν (tuple i), (coded_holds_iff S _).mpr ?_⟩
    simpa only [tuple_code] using hν

theorem solve_some_spec (S : Finset (Fin T → Fin n)) {x : Fin (n ^ T) → ℚ}
    (h : solve S = some x) :
    (∀ i, 0 ≤ x i) ∧ (∀ i, i ∉ support S → x i = 0) ∧ (∑ i, x i) = 1 ∧
      ∀ i, (∑ j, coefficient i j * x j) = rightHandSide i :=
  solveDistribution_some_spec (support S) coefficient rightHandSide h

end SingletonTransfer.UniformTupleLaw
