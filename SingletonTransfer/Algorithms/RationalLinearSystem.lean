module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Tactic.Linarith

/-!
# Exact Fourier--Motzkin elimination for rational linear systems

Rows retain their rational coefficients. The same eliminated system is
correct over every ordered field containing the rationals, including
both the rationals and the reals.
-/

@[expose] public section

namespace SingletonTransfer.RationalLinearProgram

open scoped BigOperators

structure Row (n : ℕ) where
  coeff : Fin n → ℚ
  rhs : ℚ
  deriving DecidableEq

abbrev System (n : ℕ) := List (Row n)

namespace Row

variable {n : ℕ}

def tail (r : Row (n+1)) : Row n := ⟨fun i => r.coeff i.succ, r.rhs⟩

def combine (lower upper : Row (n+1)) : Row n :=
  ⟨fun i => upper.coeff i.succ / upper.coeff 0 - lower.coeff i.succ / lower.coeff 0,
    upper.rhs / upper.coeff 0 - lower.rhs / lower.coeff 0⟩

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Holds (r : Row n) (x : Fin n → K) : Prop :=
  (∑ i, (r.coeff i : K) * x i) ≤ (r.rhs : K)

def boundary (r : Row (n+1)) (y : Fin n → K) : K :=
  ((r.rhs : K) - ∑ i, (r.coeff i.succ : K) * y i) / (r.coeff 0 : K)

omit [IsStrictOrderedRing K] in
theorem holds_cons (r : Row (n+1)) (t : K) (y : Fin n → K) :
    r.Holds (Fin.cons t y) ↔
      (r.coeff 0 : K) * t + ∑ i, (r.coeff i.succ : K) * y i ≤ (r.rhs : K) := by
  unfold Holds
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

omit [IsStrictOrderedRing K] in
theorem holds_cons_zero (r : Row (n+1)) (h : r.coeff 0 = 0)
    (t : K) (y : Fin n → K) : r.Holds (Fin.cons t y) ↔ r.tail.Holds y := by
  rw [holds_cons, h, Rat.cast_zero, zero_mul, zero_add]
  rfl

theorem holds_cons_pos (r : Row (n+1)) (h : 0 < r.coeff 0)
    (t : K) (y : Fin n → K) : r.Holds (Fin.cons t y) ↔ t ≤ r.boundary y := by
  rw [holds_cons, boundary, le_div_iff₀ (Rat.cast_pos.mpr h)]
  constructor <;> intro hh <;> nlinarith only [hh]

theorem holds_cons_neg (r : Row (n+1)) (h : r.coeff 0 < 0)
    (t : K) (y : Fin n → K) : r.Holds (Fin.cons t y) ↔ r.boundary y ≤ t := by
  rw [holds_cons, boundary, div_le_iff_of_neg (show (r.coeff 0 : K) < 0 by exact_mod_cast h)]
  constructor <;> intro hh <;> nlinarith only [hh]

theorem combine_holds_iff (lower upper : Row (n+1)) (y : Fin n → K) :
    (combine lower upper).Holds y ↔ lower.boundary y ≤ upper.boundary y := by
  simp only [Holds, combine, Rat.cast_sub, Rat.cast_div, sub_mul,
    div_mul_eq_mul_div, Finset.sum_sub_distrib, ← Finset.sum_div, boundary, sub_div]
  constructor <;> intro h <;> linarith only [h]

end Row

def eliminate {n : ℕ} (S : System (n+1)) : System n :=
  ((S.filter fun r => decide (r.coeff 0 = 0)).map Row.tail) ++
    (S.filter fun r => decide (r.coeff 0 < 0)).flatMap fun lower =>
      (S.filter fun r => decide (0 < r.coeff 0)).map fun upper => Row.combine lower upper

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Holds {n : ℕ} (S : System n) (x : Fin n → K) : Prop :=
  ∀ r ∈ S, r.Holds x

theorem holds_eliminate_iff {n : ℕ} (S : System (n+1)) (y : Fin n → K) :
    Holds (eliminate S) y ↔
      (∀ r ∈ S, r.coeff 0 = 0 → r.tail.Holds y) ∧
      ∀ lower ∈ S, lower.coeff 0 < 0 →
        ∀ upper ∈ S, 0 < upper.coeff 0 → lower.boundary y ≤ upper.boundary y := by
  simp only [Holds, eliminate, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_flatMap, List.forall_mem_filter, decide_eq_true_eq, Row.combine_holds_iff]

omit [IsStrictOrderedRing K] in
theorem exists_between_finite_bounds (L U : Finset K)
    (h : ∀ a ∈ L, ∀ b ∈ U, a ≤ b) :
    ∃ t : K, (∀ a ∈ L, a ≤ t) ∧ ∀ b ∈ U, t ≤ b := by
  classical
  by_cases hL : L.Nonempty
  · refine ⟨L.max' hL, ?_, ?_⟩
    · intro a ha
      exact L.le_max' a ha
    · intro b hb
      exact h _ (L.max'_mem hL) b hb
  · by_cases hU : U.Nonempty
    · refine ⟨U.min' hU, ?_, ?_⟩
      · intro a ha
        exact (hL ⟨a, ha⟩).elim
      · intro b hb
        exact U.min'_le b hb
    · exact ⟨0, fun a ha => (hL ⟨a, ha⟩).elim, fun b hb => (hU ⟨b, hb⟩).elim⟩

theorem exists_head_iff {n : ℕ} (S : System (n+1)) (y : Fin n → K) :
    (∃ t : K, Holds S (Fin.cons t y)) ↔ Holds (eliminate S) y := by
  classical
  rw [holds_eliminate_iff]
  constructor
  · rintro ⟨t, ht⟩
    constructor
    · intro r hr hzero
      exact (r.holds_cons_zero hzero t y).mp (ht r hr)
    · intro lower hl hlneg upper hu hupos
      exact ((lower.holds_cons_neg hlneg t y).mp (ht lower hl)).trans
        ((upper.holds_cons_pos hupos t y).mp (ht upper hu))
  · rintro ⟨hz, hpairs⟩
    let L : Finset K := ((S.filter fun r => decide (r.coeff 0 < 0)).map
      (fun r => r.boundary y)).toFinset
    let U : Finset K := ((S.filter fun r => decide (0 < r.coeff 0)).map
      (fun r => r.boundary y)).toFinset
    have hL (a : K) : a ∈ L ↔ ∃ r ∈ S, r.coeff 0 < 0 ∧ r.boundary y = a := by
      simp only [L, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨r, ⟨hr, hs⟩, he⟩
        exact ⟨r, hr, hs, he⟩
      · rintro ⟨r, hr, hs, he⟩
        exact ⟨r, ⟨hr, hs⟩, he⟩
    have hU (b : K) : b ∈ U ↔ ∃ r ∈ S, 0 < r.coeff 0 ∧ r.boundary y = b := by
      simp only [U, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨r, ⟨hr, hs⟩, he⟩
        exact ⟨r, hr, hs, he⟩
      · rintro ⟨r, hr, hs, he⟩
        exact ⟨r, ⟨hr, hs⟩, he⟩
    obtain ⟨t, htL, htU⟩ := exists_between_finite_bounds L U (by
      intro a ha b hb
      obtain ⟨lower, hl, hlneg, rfl⟩ := (hL a).mp ha
      obtain ⟨upper, hu, hupos, rfl⟩ := (hU b).mp hb
      exact hpairs lower hl hlneg upper hu hupos)
    refine ⟨t, ?_⟩
    intro r hr
    rcases lt_trichotomy (r.coeff 0) 0 with hneg | hzero | hpos
    · apply (r.holds_cons_neg hneg t y).mpr
      exact htL _ ((hL _).mpr ⟨r, hr, hneg, rfl⟩)
    · exact (r.holds_cons_zero hzero t y).mpr (hz r hr hzero)
    · apply (r.holds_cons_pos hpos t y).mpr
      exact htU _ ((hU _).mpr ⟨r, hr, hpos, rfl⟩)

end SingletonTransfer.RationalLinearProgram
