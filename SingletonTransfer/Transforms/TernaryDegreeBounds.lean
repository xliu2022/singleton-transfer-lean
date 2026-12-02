module

public import SingletonTransfer.Transforms.TernaryDegreeBalance

/-!
# Bounds for unequal root masses

A root of largest weight has weight at least the average root mass.
Its exact coordinate degree is at most the degree after balancing the
roots. The proof separately handles a root heavier than one half, where
the available remaining mass already gives a stronger bound.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

theorem quarter_le_ternaryRootDegree (q : ℕ) (hq : 5 ≤ q)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 4 : ℝ) ≤ ternaryRootDegree q s := by
  have hqR : (5 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
  have hlinear : 2 * s / (q : ℝ) ≤ 2 / (q : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [hs.2]) hqpos.le
  have hquad : ((q : ℝ) - 2) * s ^ 2 / (q : ℝ) ^ 2 ≤
      ((q : ℝ) - 2) / (q : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right
      (by nlinarith [mul_le_mul_of_nonneg_left hs2 (show 0 ≤ (q : ℝ) - 2 by linarith)])
      (sq_nonneg _)
  have hthree : 3 / (q : ℝ) ≤ 3 / 5 := by
    apply (div_le_iff₀ hqpos).mpr
    linarith
  have hbase : 1 - 2 / (q : ℝ) - ((q : ℝ) - 2) / (q : ℝ) ^ 2 =
      1 - 3 / (q : ℝ) + 2 / (q : ℝ) ^ 2 := by
    field_simp
    ring
  have hlast : 0 ≤ 2 / (q : ℝ) ^ 2 := by positivity
  unfold ternaryRootDegree
  linarith

/-- The largest root's actual coordinate degree is bounded by the
equal-root expression at the same total root mass. -/
theorem unequal_root_degree_le_ternaryRootDegree (q : ℕ) (hq : 5 ≤ q)
    {s v S₂ : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (haverage : s / (q : ℝ) ≤ v)
    (hsecond : s ^ 2 / (q : ℝ) ≤ S₂) (hself : v ^ 2 ≤ S₂) :
    1 - 2 * v + 2 * v ^ 2 - S₂ ≤ ternaryRootDegree q s := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  by_cases hvhalf : v ≤ 1 / 2
  · let u : ℝ := s / (q : ℝ)
    have hu : 0 ≤ u := div_nonneg hs.1 hqpos.le
    have hu_v : u ≤ v := haverage
    have hprod : 0 ≤ (v - u) * (1 - v - u) :=
      mul_nonneg (sub_nonneg.mpr hu_v) (by linarith)
    have hmon : -2 * v + 2 * v ^ 2 ≤ -2 * u + 2 * u ^ 2 := by
      nlinarith only [hprod]
    have heq : 1 - 2 * u + 2 * u ^ 2 - s ^ 2 / (q : ℝ) =
        ternaryRootDegree q s := by
      unfold u ternaryRootDegree
      field_simp
      ring
    linarith only [hmon, hsecond, heq]
  · have hsq : (1 - v) ^ 2 ≤ 1 / 4 := by
      have hprod : 0 ≤ (v - 1 / 2) * (3 / 2 - v) :=
        mul_nonneg (by linarith) (by linarith [hv.2])
      nlinarith only [hprod]
    have hbound : 1 - 2 * v + 2 * v ^ 2 - S₂ ≤ 1 / 4 := by
      nlinarith only [hself, hsq]
    exact hbound.trans (quarter_le_ternaryRootDegree q hq hs)

end SingletonTransfer
