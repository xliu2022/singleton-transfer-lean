module

public import SingletonTransfer.Transforms.Phi
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Balancing the root and data coordinate degrees in uniformity three

The two degree bounds have a unique crossing. Their difference is
strictly increasing, and minus three times that difference is the
derivative of the actual cubic root objective. Consequently the crossing
is its global maximum and the two coordinate degrees both equal Phi.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open Set

/-- The degree of an equally weighted root at total root mass s. -/
def ternaryRootDegree (q : ℕ) (s : ℝ) : ℝ :=
  1 - 2 * s / q - ((q : ℝ) - 2) * s ^ 2 / (q : ℝ) ^ 2

/-- The least data degree at internal data degree a. -/
def ternaryDataDegree (q : ℕ) (a s : ℝ) : ℝ :=
  1 - s ^ 2 / q - (1 - a) * (1 - s) ^ 2

/-- Data degree minus root degree, in a form with visible monotonicity. -/
def ternaryDegreeGap (q : ℕ) (a s : ℝ) : ℝ :=
  2 * s / q * (1 - s / q) - (1 - a) * (1 - s) ^ 2

theorem ternaryDegreeGap_eq (q : ℕ) (hq : 0 < q) (a s : ℝ) :
    ternaryDegreeGap q a s = ternaryDataDegree q a s - ternaryRootDegree q s := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  unfold ternaryDegreeGap ternaryDataDegree ternaryRootDegree
  field_simp
  ring

/-- The actual cubic objective is the weighted average of the two degrees. -/
theorem phiObjective_three_eq_degree_average
    (q : ℕ) (hq : 0 < q) (a s : ℝ) :
    phiObjective q 3 a s = s * ternaryRootDegree q s +
      (1 - s) * ternaryDataDegree q a s := by
  rw [phiObjective_three q hq]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  unfold ternaryRootDegree ternaryDataDegree
  field_simp
  ring

/-- Every total root mass gives a minimum coordinate degree at most Phi. -/
theorem ternary_min_degree_le_phi (q : ℕ) (hq : 0 < q) (a : ℝ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    min (ternaryRootDegree q s) (ternaryDataDegree q a s) ≤ phi q 3 a := by
  have hroot := mul_le_mul_of_nonneg_left
    (min_le_left (ternaryRootDegree q s) (ternaryDataDegree q a s)) hs.1
  have hdata := mul_le_mul_of_nonneg_left
    (min_le_right (ternaryRootDegree q s) (ternaryDataDegree q a s))
    (sub_nonneg.mpr hs.2)
  have havg := phiObjective_three_eq_degree_average q hq a s
  have hmin : min (ternaryRootDegree q s) (ternaryDataDegree q a s) ≤
      phiObjective q 3 a s := by nlinarith only [hroot, hdata, havg]
  exact hmin.trans (phiObjective_le_phi q 3 a hs)

theorem continuous_ternaryDegreeGap (q : ℕ) (a : ℝ) :
    Continuous (ternaryDegreeGap q a) := by
  unfold ternaryDegreeGap
  fun_prop

/-- There is one crossing because the data-minus-root gap is strictly
increasing throughout the full admissible interval. -/
theorem strictMonoOn_ternaryDegreeGap (q : ℕ) (hq : 5 ≤ q) {a : ℝ} (ha : a ≤ 1) :
    StrictMonoOn (ternaryDegreeGap q a) (Icc (0 : ℝ) 1) := by
  have hqR : (5 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hqpos : (0 : ℝ) < q := by linarith
  let u : ℝ := 1 / (q : ℝ)
  have hu : 0 < u := div_pos zero_lt_one hqpos
  have hu5 : u ≤ 1 / 5 := by
    apply (div_le_iff₀ hqpos).mpr
    linarith
  intro s hs t ht hst
  have hst2 : s + t ≤ 2 := by linarith [hs.2, ht.2]
  have hsmall : 0 < 2 * u - 2 * (s + t) * u ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hst2 (sq_nonneg u)
    have hbase : 0 < 2 * u * (1 - 2 * u) :=
      mul_pos (by positivity) (by linarith)
    nlinarith only [hmul, hbase]
  have hother : 0 ≤ (1 - a) * (2 - s - t) :=
    mul_nonneg (sub_nonneg.mpr ha) (by linarith [hst2])
  have hfactor : 0 < (t - s) *
      (2 * u - 2 * (s + t) * u ^ 2 + (1 - a) * (2 - s - t)) :=
    mul_pos (sub_pos.mpr hst) (by linarith only [hsmall, hother])
  have heq : ternaryDegreeGap q a t - ternaryDegreeGap q a s =
      (t - s) * (2 * u - 2 * (s + t) * u ^ 2 + (1 - a) * (2 - s - t)) := by
    unfold ternaryDegreeGap u
    ring
  exact sub_pos.mp (heq.symm ▸ hfactor)

/-- The derivative has the sign opposite to the coordinate-degree gap. -/
theorem hasDerivAt_phiObjective_three_degreeGap
    (q : ℕ) (hq : 0 < q) (a s : ℝ) :
    HasDerivAt (phiObjective q 3 a) (-3 * ternaryDegreeGap q a s) s := by
  have heq : phiObjective q 3 a = fun t : ℝ =>
      1 - 3 * t ^ 2 / (q : ℝ) + 2 * t ^ 3 / (q : ℝ) ^ 2 -
        (1 - a) * (1 - t) ^ 3 :=
    funext (phiObjective_three q hq a)
  rw [heq]
  convert ((((hasDerivAt_const s (1 : ℝ)).sub
    (((hasDerivAt_id s).pow 2).const_mul 3 |>.div_const (q : ℝ))).add
    (((hasDerivAt_id s).pow 3).const_mul 2 |>.div_const ((q : ℝ) ^ 2))).sub
    ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 3).const_mul (1 - a)))
    using 1
  · rfl
  · norm_num [ternaryDegreeGap, id_def, Pi.sub_apply]
    ring

theorem ternaryDegreeGap_one_pos (q : ℕ) (hq : 5 ≤ q) (a : ℝ) :
    0 < ternaryDegreeGap q a 1 := by
  have hqR : (5 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hinv : 1 / (q : ℝ) < 1 := (div_lt_one hqpos).mpr (by linarith)
  simpa only [ternaryDegreeGap, mul_one, sub_self, zero_pow (by decide : 3 - 1 ≠ 0),
    mul_zero, sub_zero] using mul_pos (div_pos (by norm_num : (0 : ℝ) < 2) hqpos)
      (sub_pos.mpr hinv)

/-- The unique crossing occurs strictly before full root mass; it is
strictly positive whenever the internal data degree is below one. -/
theorem exists_ternary_degree_crossing (q : ℕ) (hq : 5 ≤ q) {a : ℝ} (ha : a ≤ 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ternaryDegreeGap q a s = 0 ∧ s < 1 ∧
      (a < 1 → 0 < s) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ternaryDegreeGap q a t = 0 → t = s := by
  have hg0 : ternaryDegreeGap q a 0 ≤ 0 := by
    simp only [ternaryDegreeGap, mul_zero, zero_div, sub_zero, one_pow, mul_one,
      zero_sub]
    linarith
  obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (continuous_ternaryDegreeGap q a).continuousOn
    (show (0 : ℝ) ∈ Icc (ternaryDegreeGap q a 0) (ternaryDegreeGap q a 1) from
      ⟨hg0, (ternaryDegreeGap_one_pos q hq a).le⟩)
  have hsone : s < 1 := lt_of_le_of_ne hs.2 (by
    intro he
    have hp := ternaryDegreeGap_one_pos q hq a
    rw [← he, hzero] at hp
    exact (lt_irrefl _ hp))
  refine ⟨s, hs, hzero, hsone, ?_, ?_⟩
  · intro haone
    apply lt_of_le_of_ne hs.1
    intro he
    rw [← he] at hzero
    simp only [ternaryDegreeGap, mul_zero, zero_div, sub_zero, one_pow, mul_one,
      zero_sub, neg_eq_zero] at hzero
    linarith
  · intro t ht htz
    exact (strictMonoOn_ternaryDegreeGap q hq ha).injOn ht hs (htz.trans hzero.symm)

/-- The crossing is a global maximum of the actual root objective. -/
theorem phi_eq_at_ternary_degree_crossing (q : ℕ) (hq : 5 ≤ q) {a s : ℝ}
    (ha : a ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) (hzero : ternaryDegreeGap q a s = 0) :
    phi q 3 a = phiObjective q 3 a s := by
  have hqpos : 0 < q := by omega
  have hc := continuous_phiObjective q 3 a
  have hdiff (x : ℝ) := (hasDerivAt_phiObjective_three_degreeGap q hqpos a x).differentiableAt
  have hmono := (strictMonoOn_ternaryDegreeGap q hq ha).monotoneOn
  have hmax : IsMaxOn (phiObjective q 3 a) (Icc (0 : ℝ) 1) s := by
    have hleft : MonotoneOn (phiObjective q 3 a) (Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hc.continuousOn
        (fun x _ => (hdiff x).differentiableWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_phiObjective_three_degreeGap q hqpos a x).deriv]
      have h := hmono ⟨hx.1.le, hx.2.le.trans hs.2⟩ hs hx.2.le
      rw [hzero] at h
      linarith
    have hright : AntitoneOn (phiObjective q 3 a) (Icc s 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc s 1) hc.continuousOn
        (fun x _ => (hdiff x).differentiableWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_phiObjective_three_degreeGap q hqpos a x).deriv]
      have h := hmono hs ⟨hs.1.trans hx.1.le, hx.2.le⟩ hx.1.le
      rw [hzero] at h
      linarith
    intro x hx
    by_cases hxs : x ≤ s
    · exact hleft ⟨hx.1, hxs⟩ ⟨hs.1, le_rfl⟩ hxs
    · exact hright ⟨le_rfl, hs.2⟩ ⟨(le_of_not_ge hxs), hx.2⟩ (le_of_not_ge hxs)
  exact le_antisymm (phi_le q 3 a (fun _ ht => hmax ht)) (phiObjective_le_phi q 3 a hs)

/-- Equal root and least data degrees attain precisely Phi. -/
theorem exists_ternary_degree_balance (q : ℕ) (hq : 5 ≤ q) {a : ℝ} (ha : a ≤ 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, s < 1 ∧ (a < 1 → 0 < s) ∧
      ternaryRootDegree q s = phi q 3 a ∧ ternaryDataDegree q a s = phi q 3 a := by
  obtain ⟨s, hs, hzero, hsone, hspos, _⟩ := exists_ternary_degree_crossing q hq ha
  have hqpos : 0 < q := by omega
  have heq : ternaryDataDegree q a s = ternaryRootDegree q s := by
    rw [ternaryDegreeGap_eq q hqpos] at hzero
    exact sub_eq_zero.mp hzero
  have hvalue := phi_eq_at_ternary_degree_crossing q hq ha hs hzero
  rw [phiObjective_three_eq_degree_average q hqpos, heq] at hvalue
  have hroot : ternaryRootDegree q s = phi q 3 a := by nlinarith only [hvalue]
  exact ⟨s, hs, hsone, hspos, hroot, heq.trans hroot⟩

/-- The degree capacity has the strict numerical gap required by the
bounded root-label obstruction argument. -/
theorem ternary_phi_zero_gap (q : ℕ) (hq : 5 ≤ q) :
    1 - 3 / (q : ℝ) + 6 / (q : ℝ) ^ 2 < phi q 3 0 := by
  have hqR : (5 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hqne := hqpos.ne'
  have hinv : 1 / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr (by linarith)
  have hs : 1 - 1 / (q : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hinv, sub_le_self _ (by positivity)⟩
  have heq : phiObjective q 3 0 (1 - 1 / (q : ℝ)) -
      (1 - 3 / (q : ℝ) + 6 / (q : ℝ) ^ 2) =
      2 / (q : ℝ) ^ 5 * ((q : ℝ) ^ 2 * ((q : ℝ) - 5) + 3 * (q : ℝ) - 1) := by
    rw [phiObjective_three q (by omega)]
    field_simp
    ring
  have hnonneg : 0 ≤ (q : ℝ) ^ 2 * ((q : ℝ) - 5) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hpos : 0 < 2 / (q : ℝ) ^ 5 *
      ((q : ℝ) ^ 2 * ((q : ℝ) - 5) + 3 * (q : ℝ) - 1) :=
    mul_pos (div_pos (by norm_num) (pow_pos hqpos _)) (by linarith)
  exact (sub_pos.mp (heq.symm ▸ hpos)).trans_le (phiObjective_le_phi q 3 0 hs)

end SingletonTransfer
