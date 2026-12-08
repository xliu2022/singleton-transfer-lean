module

public import SingletonTransfer.Structure.CollisionStability

/-!
# A root set cannot omit a heavy representative near the optimum

This is the positive deficit used after Claim 3.6 to recover the data
region under the original sampling law.  It applies to every admissible
root set, not merely to a root set selected by an optimization procedure.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

def rootOmissionGap (q n : ℕ) (center w : ℝ) : ℝ :=
  min (rootStrongConcavityConstant q (n + 1) / 2 * (min center (1 - center) / 2)^2)
    (((n + 3 : ℕ) : ℝ) * center / 2 * ((1 - center) / 2)^n * w^2)

theorem rootOmissionGap_pos {q n : ℕ} (hq : n + 3 ≤ q)
    (hthreshold : (n + 1) * (n + 2) < q)
    {center w : ℝ} (hc : center ∈ Set.Ioo (0 : ℝ) 1) (hw : 0 < w) :
    0 < rootOmissionGap q n center w := by
  have hcurv := rootStrongConcavityConstant_pos q (n + 1) (by omega)
    (by simpa only [Nat.add_assoc] using hthreshold)
  have hb : 0 < 1 - center := sub_pos.mpr hc.2
  unfold rootOmissionGap
  apply lt_min
  · exact mul_pos (half_pos hcurv) (sq_pos_of_pos (half_pos (lt_min hc.1 hb)))
  · exact mul_pos (mul_pos (div_pos (mul_pos (by positivity) hc.1) (by norm_num))
      (pow_pos (half_pos hb) n)) (sq_pos_of_pos hw)

theorem rootOmissionGap_le_deficit
    {V : Type*} [Fintype V] [DecidableEq V] {q n : ℕ}
    (hq : n + 3 ≤ q) (hthreshold : (n + 1) * (n + 2) < q)
    {a center : ℝ} (ha : a ≤ 1) (hc : center ∈ Set.Ioo (0 : ℝ) 1)
    (hzero : phiObjectiveSlope q (n + 3) a center = 0)
    (P : Palette (n + 3) V) (hP : P.Rainbow) (R : Finset V) (hR : R.card ≤ q)
    {x : V → ℝ} (hx : IsProbabilityWeight x) (hdata : lagrangian (P.induce Rᶜ) ≤ a)
    {v : V} (hv : v ∉ R) {w : ℝ} (hw : 0 < w) (hweight : w ≤ x v) :
    rootOmissionGap q n center w ≤ phi q (n + 3) a - weightedValue P x := by
  let z := pushWeight (rootPartitionMap R (rootLabel R hR)) x
  let s := selectedRootMass z
  let η := min center (1 - center) / 2
  have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
    selectedRootMass_mem_unitInterval (hx.pushWeight (rootPartitionMap R (rootLabel R hR)))
  have hη : 0 < η := half_pos (lt_min hc.1 (sub_pos.mpr hc.2))
  have hcurv : 0 < rootStrongConcavityConstant q (n + 1) :=
    rootStrongConcavityConstant_pos q (n + 1) (by omega)
      (by simpa only [Nat.add_assoc] using hthreshold)
  have hj := rootPartition_joint_collision_deficit P hP R hR (by omega) hx hdata
  change phi q (n + 3) a - phiObjective q (n + 3) a s +
      ((n + 3).choose 2 : ℝ) * (1 - s)^(n + 1) * selectedRootVariance z +
      ((n + 3 : ℕ) : ℝ) * s * (1 - s)^n *
        ∑ u : (Rᶜ : Finset V), x u^2 ≤ _ at hj
  have hfirst : 0 ≤ phi q (n + 3) a - phiObjective q (n + 3) a s :=
    sub_nonneg.mpr (phiObjective_le_phi q (n + 3) a hs)
  have hvar : 0 ≤ ((n + 3).choose 2 : ℝ) * (1 - s)^(n + 1) * selectedRootVariance z :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hs.2) _))
      (selectedRootVariance_nonneg z)
  have hds : 0 ≤ ∑ u : (Rᶜ : Finset V), x u^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdat : 0 ≤ ((n + 3 : ℕ) : ℝ) * s * (1 - s)^n *
      ∑ u : (Rᶜ : Finset V), x u^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hs.1)
      (pow_nonneg (sub_nonneg.mpr hs.2) _)) hds
  by_cases hfar : η ≤ |s - center|
  · have hsquare : η^2 ≤ (s - center)^2 := by nlinarith [sq_abs (s - center)]
    have hgap := phi_quadratic_gap q (n + 1) (by omega)
      (by simpa only [Nat.add_assoc] using hthreshold) ha ⟨hc.1.le, hc.2.le⟩ hzero hs
    have hmul := mul_le_mul_of_nonneg_left hsquare (half_pos hcurv).le
    have hmin : rootOmissionGap q n center w ≤
        rootStrongConcavityConstant q (n + 1) / 2 * η^2 := min_le_left _ _
    linarith only [hmin, hmul, hgap, hj, hvar, hdat]
  · have hclose := abs_lt.mp (lt_of_not_ge hfar)
    have hηc : η ≤ center / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hηb : η ≤ (1 - center) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have hslow : center / 2 ≤ s := by linarith only [hclose.1, hηc]
    have hblow : (1 - center) / 2 ≤ 1 - s := by linarith only [hclose.2, hηb]
    have hpow := pow_le_pow_left₀ (half_pos (sub_pos.mpr hc.2)).le hblow n
    have hxw : w^2 ≤ (x v)^2 := by nlinarith only [hweight, hw]
    have hsum : w^2 ≤ ∑ u : (Rᶜ : Finset V), x u^2 := hxw.trans
      (Finset.single_le_sum (fun u (_ : u ∈ (Finset.univ : Finset (Rᶜ : Finset V))) =>
        sq_nonneg (x u)) (Finset.mem_univ (⟨v, Finset.mem_compl.mpr hv⟩ : (Rᶜ : Finset V))))
    have hlow : ((n + 3 : ℕ) : ℝ) * center / 2 * ((1 - center) / 2)^n * w^2 ≤
        ((n + 3 : ℕ) : ℝ) * s * (1 - s)^n * ∑ u : (Rᶜ : Finset V), x u^2 := by
      have hfac := mul_le_mul_of_nonneg_left hslow
        (Nat.cast_nonneg (n + 3) : (0 : ℝ) ≤ ((n + 3 : ℕ) : ℝ))
      have hprod := mul_le_mul hfac hpow
        (pow_nonneg (half_pos (sub_pos.mpr hc.2)).le n)
        (mul_nonneg (Nat.cast_nonneg _) hs.1)
      have hfinal := mul_le_mul hprod hsum (sq_nonneg w)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hs.1) (pow_nonneg (sub_nonneg.mpr hs.2) n))
      simpa only [mul_div_assoc] using hfinal
    have hmin : rootOmissionGap q n center w ≤
        ((n + 3 : ℕ) : ℝ) * center / 2 * ((1 - center) / 2)^n * w^2 := min_le_right _ _
    linarith only [hmin, hlow, hj, hfirst, hvar]

/-- All vertices of a fixed positive weight threshold belong to every
admissible root set once the deficit is below the explicit positive gap. -/
theorem heavy_vertex_mem_roots_of_small_deficit
    {V : Type*} [Fintype V] [DecidableEq V] {q n : ℕ}
    (hq : n + 3 ≤ q) (hthreshold : (n + 1) * (n + 2) < q)
    {a center : ℝ} (ha : a ≤ 1) (hc : center ∈ Set.Ioo (0 : ℝ) 1)
    (hzero : phiObjectiveSlope q (n + 3) a center = 0)
    (P : Palette (n + 3) V) (hP : P.Rainbow) (R : Finset V) (hR : R.card ≤ q)
    {x : V → ℝ} (hx : IsProbabilityWeight x) (hdata : lagrangian (P.induce Rᶜ) ≤ a)
    {w : ℝ} (hw : 0 < w)
    (hgap : phi q (n + 3) a - weightedValue P x < rootOmissionGap q n center w)
    {v : V} (hv : w ≤ x v) : v ∈ R := by
  by_contra h
  exact (not_lt_of_ge (rootOmissionGap_le_deficit hq hthreshold ha hc hzero
    P hP R hR hx hdata h hw hv)) hgap

end SingletonTransfer.Palette
