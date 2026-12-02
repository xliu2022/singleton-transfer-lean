module

public import SingletonTransfer.Regularity.CommonFaceTestCounts
public import SingletonTransfer.Regularity.LowerCountBudgets
public import Mathlib.Data.Rat.Floor

/-! Executable rational schedules for the strong counting theorem. -/

@[expose] public section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators

/-- This tolerance is fixed before every lower density and alphabet. -/
def rationalTopAmplitude (e : ℕ) (τ : ℚ) : ℚ := τ ^ e / (8 * ((e : ℚ) + 1))

def rationalTopTolerance (e : ℕ) (τ : ℚ) : ℚ := (rationalTopAmplitude e τ)^2 / 4

def rationalLowerTolerance (l : ℕ) (p : ℚ) : ℚ := p^2 / (4 * (2 * (l : ℚ) + 1))

def rationalAmplificationCount (ε μ : ℚ) : ℕ := ⌊(ε / 2) / μ⌋₊ + 1

universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

def rationalOutsideProduct (L : Finset (Finset I)) (d : Finset I → ℚ) (X : Finset I) : ℚ :=
  ∏ Y ∈ L.filter (fun Y => ¬ Y ⊆ X), d Y

def rationalCommonTestCount (L : Finset (Finset I)) (e : ℕ) (τ : ℚ)
    (d : Finset I → ℚ) : ℕ :=
  (∑ X : Finset I, rationalAmplificationCount (rationalTopAmplitude e τ)
    (rationalOutsideProduct L d X)) + 1

omit [Fintype I] [DecidableEq I] in
theorem rationalTopAmplitude_pos (e : ℕ) {τ : ℚ} (hτ : 0 < τ) :
    0 < rationalTopAmplitude e τ := div_pos (pow_pos hτ _) (by positivity)

omit [Fintype I] [DecidableEq I] in
theorem rationalTopTolerance_pos (e : ℕ) {τ : ℚ} (hτ : 0 < τ) :
    0 < rationalTopTolerance e τ :=
  div_pos (sq_pos_of_pos (rationalTopAmplitude_pos e hτ)) (by norm_num)

omit [Fintype I] [DecidableEq I] in
theorem rationalLowerTolerance_pos (l : ℕ) {p : ℚ} (hp : 0 < p) :
    0 < rationalLowerTolerance l p := div_pos (sq_pos_of_pos hp) (by positivity)

omit [Fintype I] [DecidableEq I] in
theorem rationalLowerTolerance_budget (l : ℕ) {p : ℚ} (hp : 0 < p)
    (m : ℕ) (hm : m ≤ 2 * l) :
    (m : ℝ) * (rationalLowerTolerance l p : ℝ) ≤ (1 / 4 : ℝ) * (p : ℝ)^2 := by
  have hη := rationalLowerTolerance_pos l hp
  have hmul : (2 * (l : ℚ) + 1) * rationalLowerTolerance l p = (1 / 4 : ℚ) * p^2 := by
    unfold rationalLowerTolerance
    field_simp
  have hle : (m : ℚ) * rationalLowerTolerance l p ≤ (1 / 4 : ℚ) * p^2 := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ 2*l+1 by omega)) hη.le
  have hc := (Rat.cast_le (K := ℝ)).mpr hle
  simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_pow] using hc

omit [Fintype I] [DecidableEq I] in
theorem rationalAmplificationCount_pos (ε μ : ℚ) : 0 < rationalAmplificationCount ε μ :=
  Nat.succ_pos _

omit [Fintype I] [DecidableEq I] in
theorem rationalAmplificationCount_budget {ε μ : ℚ} (hε : 0 < ε) (hμ : 0 < μ) :
    ((ε : ℝ)^2 / 4) / (rationalAmplificationCount ε μ : ℝ) +
      ((rationalAmplificationCount ε μ : ℝ) - 1) * (μ : ℝ)^2 ≤ (ε : ℝ) * μ := by
  let q := rationalAmplificationCount ε μ
  have hq : (0 : ℚ) < q := Nat.cast_pos.mpr (rationalAmplificationCount_pos ε μ)
  have hlo : ε / 2 ≤ (q : ℚ) * μ := (div_le_iff₀ hμ).mp
    (by simpa only [q, rationalAmplificationCount, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one ((ε / 2) / μ)).le)
  have hup : ((q : ℚ) - 1) * μ ≤ ε / 2 := (le_div_iff₀ hμ).mp
    (by simpa only [q, rationalAmplificationCount, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      using Nat.floor_le (div_nonneg (by positivity : 0 ≤ ε / 2) hμ.le))
  have hfirst : (ε^2 / 4) / (q : ℚ) ≤ ε*μ/2 := by
    apply (div_le_iff₀ hq).mpr
    have hprod := mul_le_mul_of_nonneg_left hlo (show 0 ≤ ε/2 by positivity)
    nlinarith only [hprod]
  have hsecond : ((q : ℚ)-1)*μ^2 ≤ ε*μ/2 := by
    have hprod := mul_le_mul_of_nonneg_right hup hμ.le
    nlinarith only [hprod]
  have hbudget : (ε^2/4)/(q : ℚ) + ((q : ℚ)-1)*μ^2 ≤ ε*μ := by
    linarith only [hfirst, hsecond]
  exact_mod_cast hbudget

omit [Fintype I] in
theorem rationalOutsideProduct_pos (L : Finset (Finset I)) (d : Finset I → ℚ)
    (hd : ∀ Y ∈ L, 0 < d Y) (X : Finset I) : 0 < rationalOutsideProduct L d X :=
  Finset.prod_pos fun Y hY => hd Y (Finset.mem_filter.mp hY).1

theorem rationalCommonTestCount_pos (L : Finset (Finset I)) (e : ℕ) (τ : ℚ)
    (d : Finset I → ℚ) : 0 < rationalCommonTestCount L e τ d := Nat.succ_pos _

theorem rationalAmplificationCount_le_common (L : Finset (Finset I)) (e : ℕ) (τ : ℚ)
    (d : Finset I → ℚ) (X : Finset I) :
    rationalAmplificationCount (rationalTopAmplitude e τ) (rationalOutsideProduct L d X) ≤
      rationalCommonTestCount L e τ d := by
  unfold rationalCommonTestCount
  exact (Finset.single_le_sum (f := fun X : Finset I =>
    rationalAmplificationCount (rationalTopAmplitude e τ) (rationalOutsideProduct L d X))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ X)).trans (Nat.le_succ _)

omit [Fintype I] [DecidableEq I] in
theorem rationalTopAmplitude_budget (T : Finset (Finset I)) {τ : ℚ} (hτ : 0 < τ)
    (d : Finset I → ℝ) (hd : ∀ X ∈ T, (τ : ℝ) ≤ d X) :
    2 * (T.card : ℝ) * (rationalTopAmplitude T.card τ : ℝ) ≤ (∏ X ∈ T, d X)/4 := by
  have hp : (τ : ℝ)^T.card ≤ ∏ X ∈ T, d X := by
    simpa only [Finset.prod_const] using
      Finset.prod_le_prod₀ (fun _ _ => (Rat.cast_pos.mpr hτ).le) hd
  have heQ : rationalTopAmplitude T.card τ * (8*((T.card : ℚ)+1)) = τ^T.card :=
    div_mul_cancel₀ _ (by positivity)
  have he : (rationalTopAmplitude T.card τ : ℝ) * (8*((T.card : ℝ)+1)) = (τ : ℝ)^T.card := by
    exact_mod_cast heQ
  have hε : (0 : ℝ) ≤ rationalTopAmplitude T.card τ :=
    (Rat.cast_pos.mpr (rationalTopAmplitude_pos T.card hτ)).le
  nlinarith only [he, hp, hε]

end SingletonTransfer.Regularity.PartiteComplex
