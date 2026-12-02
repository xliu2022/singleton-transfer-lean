module

public import SingletonTransfer.Regularity.Relative
public import Mathlib.Analysis.Real.Sqrt

/-!
# Total recolouring from an average family-energy budget

Cauchy--Schwarz is applied over all actual faces and source colours at
once. Thus the admissible raw energy gap is proportional to the number
of faces, while the resulting edit count is proportional to their total
assignment volume. No small per-face energy gap is required.
-/

@[expose] public section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u

variable {E : Type u} [Fintype E] {c : ℕ}

/-- An average squared budget controls the sum over all faces and colours. -/
theorem sum_family_errors_le_of_sum_sq (ε : E → Fin c → ℝ) {ν : ℝ}
    (hν : 0 ≤ ν)
    (hgap : (∑ e, ∑ j, (ε e j) ^ 2) ≤
      (ν / ((c : ℝ) + 1)) ^ 2 * Fintype.card E) :
    (∑ e, ∑ j, ε e j) ≤ ν * Fintype.card E := by
  have hcs : (∑ e, ∑ j, ε e j) ^ 2 ≤
      ((Fintype.card E : ℝ) * c) * (∑ e, ∑ j, (ε e j) ^ 2) := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Fintype.sum_prod_type] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (E × Fin c))
        (fun _ => (1 : ℝ)) (fun x => ε x.1 x.2))
  have hcoef : (c : ℝ) * (ν / ((c : ℝ) + 1)) ^ 2 ≤ ν ^ 2 := by
    have hd : 0 < (c : ℝ) + 1 := by positivity
    have hc : (c : ℝ) ≤ ((c : ℝ) + 1) ^ 2 := by
      have hc0 : 0 ≤ (c : ℝ) := Nat.cast_nonneg c
      nlinarith only [hc0, sq_nonneg (c : ℝ)]
    calc
      _ = (ν ^ 2 * c) / ((c : ℝ) + 1) ^ 2 := by rw [div_pow]; ring
      _ ≤ ν ^ 2 := (div_le_iff₀ (sq_pos_of_pos hd)).mpr
        (mul_le_mul_of_nonneg_left hc (sq_nonneg ν))
  have hg := mul_le_mul_of_nonneg_left hgap
    (mul_nonneg (Nat.cast_nonneg (Fintype.card E)) (Nat.cast_nonneg c))
  have hb := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (Fintype.card E : ℝ))
  have hsq : (∑ e, ∑ j, ε e j) ^ 2 ≤ (ν * Fintype.card E) ^ 2 := by
    nlinarith only [hcs, hg, hb]
  have hn : 0 ≤ ν * Fintype.card E := mul_nonneg hν (Nat.cast_nonneg _)
  nlinarith only [hsq, hn]

/-- Summing the actual per-face construction pays its rounding once per
face and its energy loss through one average family bound. -/
theorem sum_family_edits_le_of_sum_sq (ε : E → Fin c → ℝ) (edits : E → ℝ)
    {ν volume : ℝ} (hν : 0 ≤ ν) (hvolume : 0 ≤ volume) (L : ℕ)
    (hgap : (∑ e, ∑ j, (ε e j) ^ 2) ≤
      (ν / ((c : ℝ) + 1)) ^ 2 * Fintype.card E)
    (hround : (c : ℝ) * L ≤ ν * volume)
    (hedit : ∀ e, edits e ≤ volume / 2 * (∑ j, ε e j) + (c : ℝ) * L / 2) :
    (∑ e, edits e) ≤ ν * Fintype.card E * volume := by
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun e _ => hedit e)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  have henergy := mul_le_mul_of_nonneg_left
    (sum_family_errors_le_of_sum_sq ε hν hgap)
    (div_nonneg hvolume (by norm_num : (0 : ℝ) ≤ 2))
  have hround' := mul_le_mul_of_nonneg_left hround (Nat.cast_nonneg (Fintype.card E))
  nlinarith only [hsum, henergy, hround']

/-- The actual nonnegative energy gaps supply their own square-root costs. -/
theorem sum_family_sqrt_errors_le (gap : E → Fin c → ℝ)
    (hgap0 : ∀ e j, 0 ≤ gap e j) {ν : ℝ} (hν : 0 ≤ ν)
    (hgap : (∑ e, ∑ j, gap e j) ≤
      (ν / ((c : ℝ) + 1)) ^ 2 * Fintype.card E) :
    (∑ e, ∑ j, Real.sqrt (gap e j)) ≤ ν * Fintype.card E := by
  apply sum_family_errors_le_of_sum_sq (fun e j => Real.sqrt (gap e j)) hν
  simpa only [Real.sq_sqrt (hgap0 _ _)] using hgap

/-- Average actual raw energy controls the total edit count of the same
constructed source family, without a maximum over constituent gaps. -/
theorem sum_family_edits_le_of_average_gap (gap : E → Fin c → ℝ)
    (hgap0 : ∀ e j, 0 ≤ gap e j) (edits : E → ℝ)
    {ν volume : ℝ} (hν : 0 ≤ ν) (hvolume : 0 ≤ volume) (L : ℕ)
    (hgap : (∑ e, ∑ j, gap e j) ≤
      (ν / ((c : ℝ) + 1)) ^ 2 * Fintype.card E)
    (hround : (c : ℝ) * L ≤ ν * volume)
    (hedit : ∀ e, edits e ≤ volume / 2 * (∑ j, Real.sqrt (gap e j)) +
      (c : ℝ) * L / 2) :
    (∑ e, edits e) ≤ ν * Fintype.card E * volume := by
  apply sum_family_edits_le_of_sum_sq (fun e j => Real.sqrt (gap e j)) edits
    hν hvolume L ?_ hround hedit
  simpa only [Real.sq_sqrt (hgap0 _ _)] using hgap

end SingletonTransfer.Regularity
