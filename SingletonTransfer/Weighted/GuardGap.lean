module

public import SingletonTransfer.Transforms.BernsteinCollision
public import SingletonTransfer.Weighted.SelectorParameters

/-!
# The explicit guard gap

Evaluating the scalar objective at `s = 1 - a0/q` gives the displayed
manuscript bound. The last three entries in `Q(k,h)` control both errors and
ensure that this test point belongs to the interval of maximization.
-/

@[expose] public section

namespace SingletonTransfer.SelectorParameters

theorem a0_pos (k : ℕ) : 0 < a0 k := by
  have hA := MomentBounds.one_le_correction k
  have hc : 0 ≤ c k := Nat.cast_nonneg _
  unfold a0
  linarith

theorem a0_div_le_half {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) :
    a0 k / (q : ℝ) ≤ 1 / 2 :=
  (div_le_iff₀ (q_pos_real hk hq)).mpr (by linarith only [(bounds hq).samplingLinear])

theorem guard_testPoint_mem {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) :
    1 - a0 k / (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have ha0 := div_pos (a0_pos k) (q_pos_real hk hq)
  have ha1 := a0_div_le_half hk hq
  constructor <;> linarith

theorem guard_square_error_le_half {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) :
    c k * a0 k ^ 2 / (q : ℝ) ≤ 1 / 2 :=
  (div_le_iff₀ (q_pos_real hk hq)).mpr (by nlinarith only [(bounds hq).samplingSquare])

theorem guard_power_error_le_half {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) :
    a0 k ^ k / (q : ℝ) ^ (k - 2) ≤ 1 / 2 := by
  have hqr := q_pos_real hk hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.succ_le_iff.mpr (q_pos hk hq))
  have hpow : (q : ℝ) ≤ (q : ℝ) ^ (k - 2) := by
    simpa only [pow_one] using pow_le_pow_right₀ hq1 (by omega : 1 ≤ k - 2)
  apply (div_le_iff₀ (pow_pos hqr (k - 2))).mpr
  linarith only [(bounds hq).samplingPower, hpow]

theorem guard_numerator_margin {k : ℕ} (hk : 3 ≤ k) :
    c k < 2 * c k * a0 k - MomentBounds.correction k - 1 := by
  have hA := MomentBounds.one_le_correction k
  have hc := one_le_c hk
  have hmul := mul_le_mul_of_nonneg_right hc (a0_pos k).le
  simp only [one_mul] at hmul
  unfold a0 at hmul ⊢
  nlinarith only [hA, hc, hmul]

private theorem guard_evaluation_eq {k q : ℕ} (hk : 2 ≤ k) (hq : (q : ℝ) ≠ 0)
    (a : ℝ) :
    (1 - c k * (1 - a / (q : ℝ)) ^ 2 / (q : ℝ) - (a / (q : ℝ)) ^ k) -
        MomentBounds.threshold k (q : ℝ) =
      (2 * c k * a - MomentBounds.correction k - c k * a ^ 2 / (q : ℝ) -
        a ^ k / (q : ℝ) ^ (k - 2)) / (q : ℝ) ^ 2 := by
  have hpow : (q : ℝ) ^ k = (q : ℝ) ^ (k - 2) * (q : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  unfold MomentBounds.threshold c
  rw [div_pow, hpow]
  field_simp [hq]
  ring

/-- The displayed fractional lower bound in the manuscript's guard-gap
equation, obtained by evaluating the actual maximum at `1-a0/q`. -/
theorem guard_gap_lower_bound {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) :
    (2 * c k * a0 k - MomentBounds.correction k - c k * a0 k ^ 2 / (q : ℝ) -
      a0 k ^ k / (q : ℝ) ^ (k - 2)) / (q : ℝ) ^ 2 ≤
      phi q k 0 - MomentBounds.threshold k (q : ℝ) := by
  have hs := guard_testPoint_mem hk hq
  have hB := bernstein_ge_one_sub_collision q k (q_pos hk hq) hs
  have hmax := phiObjective_le_phi q k 0 hs
  have hc : 1 - (1 - a0 k / (q : ℝ)) = a0 k / (q : ℝ) := by ring
  simp only [phiObjective, sub_zero, one_mul, hc] at hmax
  rw [← guard_evaluation_eq (by omega : 2 ≤ k) (q_pos_real hk hq).ne' (a0 k)]
  change 1 - c k * (1 - a0 k / (q : ℝ)) ^ 2 / (q : ℝ) ≤
    bernstein q k (1 - a0 k / (q : ℝ)) at hB
  linarith only [hB, hmax]

/-- The guard gap follows from the original `Q(k,h)` alone. In particular,
no independent collision estimate or gap hypothesis is needed. -/
theorem guard_gap {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) :
    (k.choose 2 : ℝ) / (q : ℝ) ^ 2 <
      phi q k 0 - MomentBounds.threshold k (q : ℝ) := by
  have hnum : c k <
      2 * c k * a0 k - MomentBounds.correction k - c k * a0 k ^ 2 / (q : ℝ) -
        a0 k ^ k / (q : ℝ) ^ (k - 2) := by
    have hmargin := guard_numerator_margin hk
    have hsquare := guard_square_error_le_half hk hq
    have hpower := guard_power_error_le_half hk hq
    linarith only [hmargin, hsquare, hpower]
  exact (div_lt_div_of_pos_right hnum (sq_pos_of_pos (q_pos_real hk hq))).trans_le
    (guard_gap_lower_bound hk hq)

end SingletonTransfer.SelectorParameters
