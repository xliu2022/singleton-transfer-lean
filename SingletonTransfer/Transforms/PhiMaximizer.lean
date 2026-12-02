module

public import SingletonTransfer.Transforms.BernsteinConcavity
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The unique interior maximizer and strict monotonicity of Phi

The actual derivative is strictly decreasing. Its endpoint signs give
one zero in (0,1), and the derivative signs on either side make that zero
the global maximum of the original objective. This supplies the precise
stationarity equation without any unproved maximizer assumption.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open scoped Polynomial
open Polynomial Set

/-- The exact stationarity expression for the actual scalar objective. -/
def phiObjectiveSlope (q k : ℕ) (a s : ℝ) : ℝ :=
  deriv (bernstein q k) s + (k : ℝ) * (1 - a) * (1 - s) ^ (k - 1)

theorem hasDerivAt_phiObjective (q k : ℕ) (a s : ℝ) :
    HasDerivAt (phiObjective q k a) (phiObjectiveSlope q k a s) s := by
  convert (hasDerivAt_bernstein q k s).sub
    ((((hasDerivAt_id s).const_sub 1).pow k).const_mul (1 - a)) using 1
  · rfl
  · rw [phiObjectiveSlope, deriv_bernstein]
    simp only [id_eq]
    ring

theorem deriv_phiObjective (q k : ℕ) (a s : ℝ) :
    deriv (phiObjective q k a) s = phiObjectiveSlope q k a s :=
  (hasDerivAt_phiObjective q k a s).deriv

theorem continuous_phiObjectiveSlope (q k : ℕ) (a : ℝ) :
    Continuous (phiObjectiveSlope q k a) := by
  have hc : Continuous (deriv (bernstein q k)) := by
    have heq := funext (deriv_bernstein q k)
    rw [heq]
    exact (rootBernsteinPolynomial q k).derivative.differentiable_aeval.continuous
  exact hc.add (continuous_const.mul ((continuous_const.sub continuous_id).pow (k - 1)))

theorem deriv_bernstein_zero (q k : ℕ) (hq : 0 < q) :
    deriv (bernstein q k) 0 = 0 := by
  rw [deriv_bernstein, ← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero,
    derivative_rootBernsteinPolynomial_zero q k hq, map_zero]

theorem phiObjectiveSlope_zero (q k : ℕ) (hq : 0 < q) (a : ℝ) :
    phiObjectiveSlope q k a 0 = (k : ℝ) * (1 - a) := by
  simp [phiObjectiveSlope, deriv_bernstein_zero q k hq]

/-- At full root mass the derivative is negative. -/
theorem phiObjectiveSlope_one_neg (q n : ℕ) (hq : n + 2 ≤ q) (a : ℝ) :
    phiObjectiveSlope q (n + 2) a 1 < 0 := by
  have hqpos : 0 < q := by omega
  have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hqpos
  have ha : 0 < rootBernsteinCoefficient q (n + 1) :=
    rootBernsteinCoefficient_pos hqpos (by omega)
  have hdiff : rootBernsteinCoefficient q (n + 2) -
      rootBernsteinCoefficient q (n + 1) < 0 := by
    rw [show n + 2 = (n + 1) + 1 by omega,
      rootBernsteinCoefficient_succ hqpos (by omega : n + 1 ≤ q)]
    apply sub_neg.mpr
    apply (div_lt_iff₀ hqQ).mpr
    have hprod : 0 < rootBernsteinCoefficient q (n + 1) * ((n + 1 : ℕ) : ℚ) :=
      mul_pos ha (Nat.cast_pos.mpr (Nat.succ_pos n))
    nlinarith
  simp only [phiObjectiveSlope, sub_self, show n + 2 - 1 = n + 1 by omega, zero_pow (Nat.succ_ne_zero n),
    mul_zero, add_zero, deriv_bernstein]
  rw [show n + 2 = (n + 1) + 1 by omega, rootBernsteinPolynomial,
    derivative_weightedBernsteinPolynomial_succ]
  simp only [map_mul, map_add, map_natCast, map_one]
  apply mul_neg_of_pos_of_neg (by positivity)
  rw [aeval_def, eval₂_eq_eval_map, map_weightedBernsteinPolynomial,
    weightedBernsteinPolynomial_eval_one]
  change ((rootBernsteinCoefficient q (n + 1 + 1) -
    rootBernsteinCoefficient q (n + 1) : ℚ) : ℝ) < 0
  exact_mod_cast hdiff

/-- The derivative strictly decreases over the whole admissible interval. -/
theorem strictAntiOn_phiObjectiveSlope (q n : ℕ) (hq : n + 2 ≤ q)
    (hthreshold : n * (n + 1) < q) {a : ℝ} (ha : a ≤ 1) :
    StrictAntiOn (phiObjectiveSlope q (n + 2) a) (Icc (0 : ℝ) 1) := by
  have hB := (strictConcaveOn_bernstein q n hq hthreshold).strictAntiOn_deriv
    (fun s _ => (hasDerivAt_bernstein q (n + 2) s).differentiableAt)
  intro s hs t ht hst
  have hp : (1 - t) ^ (n + 2 - 1) ≤ (1 - s) ^ (n + 2 - 1) :=
    pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (by linarith) _
  have hfactor : 0 ≤ ((n + 2 : ℕ) : ℝ) * (1 - a) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ha)
  exact add_lt_add_of_lt_of_le (hB hs ht hst)
    (mul_le_mul_of_nonneg_left hp hfactor)

theorem strictConcaveOn_phiObjective (q n : ℕ) (hq : n + 2 ≤ q)
    (hthreshold : n * (n + 1) < q) {a : ℝ} (ha : a ≤ 1) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (phiObjective q (n + 2) a) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _)
    (continuous_phiObjective q (n + 2) a).continuousOn
  intro s hs t ht hst
  simp only [deriv_phiObjective]
  exact strictAntiOn_phiObjectiveSlope q n hq hthreshold ha
    (interior_subset hs) (interior_subset ht) hst

/-- The unique stationarity zero is a global maximum of the actual objective. -/
theorem phi_eq_at_stationarity (q n : ℕ) (hq : n + 2 ≤ q)
    (hthreshold : n * (n + 1) < q) {a s : ℝ} (ha : a ≤ 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hzero : phiObjectiveSlope q (n + 2) a s = 0) :
    phi q (n + 2) a = phiObjective q (n + 2) a s := by
  have hc := continuous_phiObjective q (n + 2) a
  have hdiff (x : ℝ) := (hasDerivAt_phiObjective q (n + 2) a x).differentiableAt
  have hanti := (strictAntiOn_phiObjectiveSlope q n hq hthreshold ha).antitoneOn
  have hmax : IsMaxOn (phiObjective q (n + 2) a) (Icc (0 : ℝ) 1) s := by
    have hleft : MonotoneOn (phiObjective q (n + 2) a) (Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hc.continuousOn
        (fun x _ => (hdiff x).differentiableWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      rw [deriv_phiObjective]
      have h := hanti ⟨hx.1.le, hx.2.le.trans hs.2⟩ hs hx.2.le
      rwa [hzero] at h
    have hright : AntitoneOn (phiObjective q (n + 2) a) (Icc s 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc s 1) hc.continuousOn
        (fun x _ => (hdiff x).differentiableWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      rw [deriv_phiObjective]
      have h := hanti hs ⟨hs.1.trans hx.1.le, hx.2.le⟩ hx.1.le
      rwa [hzero] at h
    intro x hx
    by_cases hxs : x ≤ s
    · exact hleft ⟨hx.1, hxs⟩ ⟨hs.1, le_rfl⟩ hxs
    · exact hright ⟨le_rfl, hs.2⟩ ⟨le_of_not_ge hxs, hx.2⟩ (le_of_not_ge hxs)
  exact le_antisymm (phi_le q (n + 2) a (fun _ ht => hmax ht))
    (phiObjective_le_phi q (n + 2) a hs)

/-- For every a<1, the maximum occurs at its unique interior stationary point. -/
theorem exists_phi_maximizer_interior (q n : ℕ) (hq : n + 2 ≤ q)
    (hthreshold : n * (n + 1) < q) {a : ℝ} (ha : a < 1) :
    ∃ s ∈ Ioo (0 : ℝ) 1,
      phi q (n + 2) a = phiObjective q (n + 2) a s ∧
      phiObjectiveSlope q (n + 2) a s = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, phiObjective q (n + 2) a t = phi q (n + 2) a → t = s := by
  have hqpos : 0 < q := by omega
  have hzeroPos : 0 < phiObjectiveSlope q (n + 2) a 0 := by
    rw [phiObjectiveSlope_zero q (n + 2) hqpos]
    exact mul_pos (by positivity) (sub_pos.mpr ha)
  have honeNeg := phiObjectiveSlope_one_neg q n hq a
  obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    (continuous_phiObjectiveSlope q (n + 2) a).continuousOn ⟨honeNeg.le, hzeroPos.le⟩
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (by
    intro he
    have hz := hzero
    rw [← he] at hz
    linarith only [hz, hzeroPos])
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 (by
    intro he
    rw [← he, hzero] at honeNeg
    exact lt_irrefl _ honeNeg)
  have hvalue := phi_eq_at_stationarity q n hq hthreshold ha.le hs hzero
  refine ⟨s, ⟨hs0, hs1⟩, hvalue, hzero, ?_⟩
  intro t ht htmax
  apply (strictConcaveOn_phiObjective q n hq hthreshold ha.le).eq_of_isMaxOn _ _ ht hs
  · intro x hx
    rw [htmax]
    exact phiObjective_le_phi q (n + 2) a hx
  · intro x hx
    rw [← hvalue]
    exact phiObjective_le_phi q (n + 2) a hx

/-- The polynomial transformation is strictly increasing on [0,1]. -/
theorem strictMonoOn_phi (q n : ℕ) (hq : n + 2 ≤ q)
    (hthreshold : n * (n + 1) < q) : StrictMonoOn (phi q (n + 2)) (Icc (0 : ℝ) 1) := by
  intro a _ha b hb hab
  obtain ⟨s, hs, hvalue, _hzero, _hunique⟩ :=
    exists_phi_maximizer_interior q n hq hthreshold (hab.trans_le hb.2)
  have hgain : 0 < (b - a) * (1 - s) ^ (n + 2) :=
    mul_pos (sub_pos.mpr hab) (pow_pos (sub_pos.mpr hs.2) _)
  have hstrict : phiObjective q (n + 2) a s < phiObjective q (n + 2) b s := by
    unfold phiObjective
    nlinarith only [hgain]
  rw [hvalue]
  exact hstrict.trans_le (phiObjective_le_phi q (n + 2) b ⟨hs.1.le, hs.2.le⟩)

end SingletonTransfer
