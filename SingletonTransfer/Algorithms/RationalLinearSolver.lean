module

public import SingletonTransfer.Algorithms.RationalLinearSystem
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.OfFn

/-!
# An executable exact rational linear solver

Fourier--Motzkin elimination decides feasibility using rational arithmetic.
For a feasible system, constructive enumeration returns an actual rational
solution. The search terminates by the proved elimination theorem. The
same decision is equivalent to real feasibility, including lower-dimensional
polyhedra and systems of exact equalities expressed as two inequalities.
-/

@[expose] public section

namespace SingletonTransfer.RationalLinearProgram

open scoped BigOperators

def feasible : (n : ℕ) → System n → Bool
  | 0, S => S.all fun r => decide (0 ≤ r.rhs)
  | n+1, S => feasible n (eliminate S)

theorem feasible_iff_exists {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) (S : System n) : feasible n S = true ↔ ∃ x : Fin n → K, Holds S x := by
  induction n with
  | zero =>
    simp only [feasible, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      intro r hr
      simpa only [Row.Holds, Finset.univ_eq_empty, Finset.sum_empty] using
        (Rat.cast_nonneg.mpr (h r hr) : (0 : K) ≤ (r.rhs : K))
    · rintro ⟨x, hx⟩ r hr
      apply (Rat.cast_nonneg (K := K)).mp
      simpa only [Row.Holds, Finset.univ_eq_empty, Finset.sum_empty] using hx r hr
  | succ n ih =>
    change feasible n (eliminate S) = true ↔ _
    rw [ih]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨t, ht⟩ := (exists_head_iff S y).mpr hy
      exact ⟨Fin.cons t y, ht⟩
    · rintro ⟨x, hx⟩
      refine ⟨Fin.tail x, (exists_head_iff S (Fin.tail x)).mp ⟨x 0, ?_⟩⟩
      simpa only [Fin.cons_self_tail] using hx

theorem real_feasible_iff_rat {n : ℕ} (S : System n) :
    (∃ x : Fin n → ℝ, Holds S x) ↔ ∃ x : Fin n → ℚ, Holds S x :=
  (feasible_iff_exists (K := ℝ) n S).symm.trans (feasible_iff_exists (K := ℚ) n S)

instance instDecidableRowHoldsRat {n : ℕ} (r : Row n) (x : Fin n → ℚ) :
    Decidable (r.Holds x) :=
  inferInstanceAs (Decidable ((∑ i, (r.coeff i : ℚ) * x i) ≤ (r.rhs : ℚ)))

instance instDecidableHoldsRat {n : ℕ} (S : System n) (x : Fin n → ℚ) :
    Decidable (Holds S x) := inferInstanceAs (Decidable (∀ r ∈ S, r.Holds x))

def solve {n : ℕ} (S : System n) : Option (Fin n → ℚ) :=
  if h : feasible n S = true then
    some (Encodable.choose ((feasible_iff_exists (K := ℚ) n S).mp h))
  else none

theorem solve_isSome_eq {n : ℕ} (S : System n) : (solve S).isSome = feasible n S := by
  unfold solve
  split_ifs with h
  · simp only [Option.isSome_some, h]
  · cases hbool : feasible n S with
    | false => rfl
    | true => exact (h hbool).elim

theorem solve_isSome_iff {n : ℕ} (S : System n) :
    (solve S).isSome = true ↔ ∃ x : Fin n → ℝ, Holds S x := by
  rw [solve_isSome_eq, feasible_iff_exists (K := ℝ)]

theorem solve_some_spec {n : ℕ} (S : System n) {x : Fin n → ℚ}
    (h : solve S = some x) : Holds S x := by
  unfold solve at h
  split_ifs at h with hf
  · cases h
    exact Encodable.choose_spec ((feasible_iff_exists (K := ℚ) n S).mp hf)

def ofMatrix {m n : ℕ} (a : Fin m → Fin n → ℚ) (b : Fin m → ℚ) : System n :=
  List.ofFn fun i => ⟨a i, b i⟩

theorem holds_ofMatrix_iff {K : Type*} [Field K] [LinearOrder K]
    {m n : ℕ} (a : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (x : Fin n → K) :
    Holds (ofMatrix a b) x ↔ ∀ i, (∑ j, (a i j : K) * x j) ≤ (b i : K) := by
  simp only [Holds, ofMatrix, List.forall_mem_ofFn_iff, Row.Holds]

def solveMatrix {m n : ℕ} (a : Fin m → Fin n → ℚ) (b : Fin m → ℚ) :
    Option (Fin n → ℚ) := solve (ofMatrix a b)

theorem solveMatrix_isSome_iff {m n : ℕ} (a : Fin m → Fin n → ℚ) (b : Fin m → ℚ) :
    (solveMatrix a b).isSome = true ↔
      ∃ x : Fin n → ℝ, ∀ i, (∑ j, (a i j : ℝ) * x j) ≤ (b i : ℝ) := by
  rw [solveMatrix, solve_isSome_iff]
  exact exists_congr fun x => holds_ofMatrix_iff a b x

theorem solveMatrix_some_spec {m n : ℕ} (a : Fin m → Fin n → ℚ) (b : Fin m → ℚ)
    {x : Fin n → ℚ} (h : solveMatrix a b = some x) :
    ∀ i, (∑ j, a i j * x j) ≤ b i := by
  exact (holds_ofMatrix_iff a b x).mp (solve_some_spec (ofMatrix a b) h)

end SingletonTransfer.RationalLinearProgram
