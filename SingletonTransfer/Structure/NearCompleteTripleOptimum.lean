module

public import SingletonTransfer.Structure.NearCompleteTripleExpansion

/-!
# Unique uniform optimum after deleting a sparse regular triple system

For at least 1000 vertices, deleting any actual 3-regular triple system
from the complete triple system leaves a graph whose unique maximizing
probability weight is uniform. The numerical threshold is deliberately
generous; the argument proves the optimum and uniqueness from the actual
finite edge polynomial.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.NearComplete

open KGraph Palette
open scoped BigOperators

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Exact uniform density of every complement of a 3-regular triple system. -/
theorem uniformValue_tripleComplement_regular (S : KGraph 3 V)
    (hdeg : ∀ v, S.vertexDegree v = 3) (hN : 0 < Fintype.card V) :
    (tripleComplement S).uniformValue =
      1 - 3 / (Fintype.card V : ℝ) - 4 / (Fintype.card V : ℝ) ^ 2 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [uniformValue, weightedValue_tripleComplement, weightedValue_completeTriple,
    weightedValue_constant, card_edges_regular S hdeg]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem weightedValue_completeTriple_le_one_sub_sq (x : V → ℝ)
    (hx : IsProbabilityWeight x) :
    weightedValue (completeTriple V).toPalette x ≤ 1 - ∑ v, x v ^ 2 := by
  have hc : (∑ v, x v ^ 3) ≤ ∑ v, x v ^ 2 := by
    apply Finset.sum_le_sum
    intro v _
    have h := mul_le_mul_of_nonneg_right (hx.le_one v) (sq_nonneg (x v))
    nlinarith only [h]
  rw [weightedValue_completeTriple, hx.2]
  norm_num only [one_pow, mul_one]
  linarith only [hc]

theorem weightedValue_tripleComplement_le_one_sub_sq (S : KGraph 3 V)
    (x : V → ℝ) (hx : IsProbabilityWeight x) :
    weightedValue (tripleComplement S).toPalette x ≤ 1 - ∑ v, x v ^ 2 := by
  rw [weightedValue_tripleComplement]
  exact (sub_le_self _ (weightedValue_nonneg S.toPalette hx.1)).trans
    (weightedValue_completeTriple_le_one_sub_sq x hx)

/-- A weighting reaching the uniform value cannot concentrate mass on
any vertex. This estimate is derived from the actual graph polynomial. -/
theorem coordinate_le_tenth_of_ge_uniform (S : KGraph 3 V)
    (hdeg : ∀ v, S.vertexDegree v = 3) (hN : 1000 ≤ Fintype.card V)
    (x : V → ℝ) (hx : IsProbabilityWeight x)
    (hge : (tripleComplement S).uniformValue ≤ weightedValue (tripleComplement S).toPalette x) :
    ∀ v, x v ≤ (1 / 10 : ℝ) := by
  have hn0 : 0 < Fintype.card V := by omega
  have hn : (1000 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  have ha0 : 0 ≤ 1 / (Fintype.card V : ℝ) := by positivity
  have ha : 1 / (Fintype.card V : ℝ) ≤ (1 / 1000 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hn
  have ha2 : (1 / (Fintype.card V : ℝ)) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ ha0 ha 2
  rw [uniformValue_tripleComplement_regular S hdeg hn0] at hge
  have hb := weightedValue_tripleComplement_le_one_sub_sq S x hx
  intro v
  have hv : x v ^ 2 ≤ ∑ v, x v ^ 2 :=
    Finset.single_le_sum (fun w _ => sq_nonneg (x w)) (Finset.mem_univ v)
  have hr : (4 : ℝ) / (Fintype.card V : ℝ) ^ 2 =
      4 * (1 / (Fintype.card V : ℝ)) ^ 2 := by ring
  rw [hr] at hge
  have hr' : (3 : ℝ) / (Fintype.card V : ℝ) = 3 * (1 / (Fintype.card V : ℝ)) := by ring
  rw [hr'] at hge
  nlinarith only [hge, hb, hv, ha, ha2]

/-- Once a weighting reaches the uniform value, the actual polynomial
has a strict squared-distance loss unless that weighting is uniform. -/
theorem weightedValue_gap_of_ge_uniform (S : KGraph 3 V)
    (hdeg : ∀ v, S.vertexDegree v = 3) (hN : 1000 ≤ Fintype.card V)
    (x : V → ℝ) (hx : IsProbabilityWeight x)
    (hge : (tripleComplement S).uniformValue ≤ weightedValue (tripleComplement S).toPalette x) :
    weightedValue (tripleComplement S).toPalette x - (tripleComplement S).uniformValue ≤
      -(1 / 2 : ℝ) * ∑ v, (x v - 1 / (Fintype.card V : ℝ)) ^ 2 := by
  let a : ℝ := 1 / (Fintype.card V : ℝ)
  let y : V → ℝ := fun v => x v - a
  have hn : (1000 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have ha : (Fintype.card V : ℝ) * a = 1 := mul_one_div_cancel hn0
  have ha0 : 0 ≤ a := by positivity
  have hamax : a ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hn
  have hy : ∑ v, y v = 0 := by
    dsimp only [y]
    rw [Finset.sum_sub_distrib, hx.2]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ha, sub_self]
  have hbound : ∀ v, |y v| ≤ (1 / 10 : ℝ) := by
    intro v
    apply abs_le.mpr
    dsimp only [y]
    have hp := coordinate_le_tenth_of_ge_uniform S hdeg hN x hx hge v
    constructor
    · linarith only [hx.1 v, hamax]
    · linarith only [hp, ha0]
  have hh := tripleComplement_centered_upper S hdeg a (1 / 10) ha ha0
    (by norm_num) y hy hbound
  have he : (fun v => a + y v) = x := by funext v; dsimp [y]; ring
  rw [he] at hh
  have hc : -3 + 24 * a + 20 * (1 / 10 : ℝ) ≤ -(1 / 2 : ℝ) := by linarith only [hamax]
  have hn2 : 0 ≤ ∑ v, y v ^ 2 := Finset.sum_nonneg (fun v _ => sq_nonneg (y v))
  exact hh.trans (mul_le_mul_of_nonneg_right hc hn2)

/-- Uniform weight is the only probability weight reaching or exceeding
its value. No optimization or uniqueness premise is supplied. -/
theorem eq_uniform_of_weightedValue_ge_uniform (S : KGraph 3 V)
    (hdeg : ∀ v, S.vertexDegree v = 3) (hN : 1000 ≤ Fintype.card V)
    (x : V → ℝ) (hx : IsProbabilityWeight x)
    (hge : (tripleComplement S).uniformValue ≤ weightedValue (tripleComplement S).toPalette x) :
    x = fun _ => 1 / (Fintype.card V : ℝ) := by
  have hg := weightedValue_gap_of_ge_uniform S hdeg hN x hx hge
  have hsum : (∑ v, (x v - 1 / (Fintype.card V : ℝ)) ^ 2) = 0 := by
    have hnonneg := Finset.sum_nonneg (fun v (_ : v ∈ (Finset.univ : Finset V)) =>
      sq_nonneg (x v - 1 / (Fintype.card V : ℝ)))
    linarith only [hg, hge, hnonneg]
  funext v
  have hv := (Finset.sum_eq_zero_iff_of_nonneg
    (fun w (_ : w ∈ (Finset.univ : Finset V)) => sq_nonneg (x w - 1 / (Fintype.card V : ℝ)))).mp hsum v
      (Finset.mem_univ v)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hv)

theorem weightedValue_le_uniform (S : KGraph 3 V)
    (hdeg : ∀ v, S.vertexDegree v = 3) (hN : 1000 ≤ Fintype.card V)
    (x : V → ℝ) (hx : IsProbabilityWeight x) :
    weightedValue (tripleComplement S).toPalette x ≤ (tripleComplement S).uniformValue := by
  by_cases h : (tripleComplement S).uniformValue ≤ weightedValue (tripleComplement S).toPalette x
  · rw [eq_uniform_of_weightedValue_ge_uniform S hdeg hN x hx h]
    exact le_rfl
  · exact le_of_not_ge h

theorem lagrangian_tripleComplement (S : KGraph 3 V)
    (hdeg : ∀ v, S.vertexDegree v = 3) (hN : 1000 ≤ Fintype.card V) :
    lagrangian (tripleComplement S).toPalette = (tripleComplement S).uniformValue := by
  apply le_antisymm
  · exact lagrangian_le _ (tripleComplement S).uniformValue_nonneg
      (weightedValue_le_uniform S hdeg hN)
  · exact (tripleComplement S).uniformValue_le_lagrangian (by omega)

end SingletonTransfer.Structure.NearComplete
