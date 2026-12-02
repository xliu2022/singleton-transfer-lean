module

public import SingletonTransfer.Transforms.TernaryPolynomialSemantics
public import SingletonTransfer.Transforms.TernaryPolynomialApproximation
public import SingletonTransfer.Transforms.RationalPolynomialGridSearch

/-!
# Executable uniform ternary repair stability

The tolerance is a positive rational found by terminating finite search.
Its predicate checks only rational polynomial values on a finite grid.
The theorem covers every real deficient capacity and every actual mass
vector in the required range, before any palette is chosen.
-/

@[expose] public section

namespace SingletonTransfer

open scoped BigOperators
open RationalPolynomial TernaryPolynomial

def effectiveTernaryRepairTolerance (q : ℕ) (hq : 5 ≤ q)
    {κ ζ e : ℚ} (hκ : 0 < κ) (hζ : 0 < ζ) (he : 0 < e) : ℚ :=
  min (1/2) (certificateTolerance (inputs q κ) (outputs q κ ζ e)
    (zero_inputs_imply_outputs q hq hκ hζ he))

theorem effectiveTernaryRepairTolerance_pos (q : ℕ) (hq : 5 ≤ q)
    {κ ζ e : ℚ} (hκ : 0 < κ) (hζ : 0 < ζ) (he : 0 < e) :
    0 < effectiveTernaryRepairTolerance q hq hκ hζ he :=
  lt_min (by norm_num) (certificateTolerance_pos _ _ _)

theorem effectiveTernaryRepairTolerance_le_half (q : ℕ) (hq : 5 ≤ q)
    {κ ζ e : ℚ} (hκ : 0 < κ) (hζ : 0 < ζ) (he : 0 < e) :
    effectiveTernaryRepairTolerance q hq hκ hζ he ≤ 1/2 := min_le_left _ _

/-- The executable rational output satisfies the full original scalar
repair contract, uniformly in all real mass parameters. -/
theorem effectiveTernaryRepairTolerance_spec (q : ℕ) (hq : 5 ≤ q)
    {κ ζ e : ℚ} (hκ : 0 < κ) (hζ : 0 < ζ) (he : 0 < e)
    {density crossing : ℝ} (ha : density ∈ Set.Icc (0 : ℝ) (1-(κ : ℝ)))
    (hs : crossing ∈ Set.Icc (0 : ℝ) 1)
    (hcross : ternaryDegreeGap q density crossing = 0)
    (v : Fin q → ℝ) (hv : ∀ i, 0 ≤ v i) (hsum : (∑ i, v i) ≤ 1)
    {removed loss : ℝ}
    (hz : removed ∈ Set.Icc (0 : ℝ) (effectiveTernaryRepairTolerance q hq hκ hζ he : ℝ))
    (hε : loss ∈ Set.Icc (0 : ℝ) (effectiveTernaryRepairTolerance q hq hκ hζ he : ℝ))
    (hroot : phi q 3 density-loss ≤ ternaryRootDegree q (∑ i, v i))
    (hdata : phi q 3 density-loss ≤
      1-(∑ i, v i^2)-(1-density)*(1-∑ i, v i)^2) :
    TernaryRootRepairConditions q (κ : ℝ) (ζ : ℝ) (e : ℝ) density v removed loss := by
  let D := certificateTolerance (inputs q κ) (outputs q κ ζ e)
    (zero_inputs_imply_outputs q hq hκ hζ he)
  have hD : 0 < D := certificateTolerance_pos _ _ _
  have hδD : (effectiveTernaryRepairTolerance q hq hκ hζ he : ℝ) ≤ D := by
    exact_mod_cast (min_le_right (1/2) D)
  have hhalf : (effectiveTernaryRepairTolerance q hq hκ hζ he : ℝ) ≤ 1/2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (effectiveTernaryRepairTolerance_le_half q hq hκ hζ he)
  have hκR : (0 : ℝ) < κ := Rat.cast_pos.mpr hκ
  have ha1 : density ≤ 1 := by linarith only [ha.2, hκR]
  have hv1 (i : Fin q) : v i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)).trans hsum
  let x := point v density crossing removed loss
  have hx : x ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) := point_mem
    ⟨hv, hv1⟩ ⟨ha.1, ha1⟩ hs
    ⟨hz.1, by linarith only [hz.2, hhalf]⟩
    ⟨hε.1, by linarith only [hε.2, hhalf]⟩
  have hphi := (ternary_degrees_eq_phi_at_crossing q hq ha1 hs hcross).1
  have hf := inputs_lowerBound q κ v (Rat.cast_nonneg.mpr hD.le) ha.2 hsum hcross hphi
    (hz.2.trans hδD) (hε.2.trans hδD) hroot hdata
  have hg := certificateTolerance_spec (inputs q κ) (outputs q κ ζ e)
    (zero_inputs_imply_outputs q hq hκ hζ he) hx hf
  have hphi' : ternaryRootDegree q ((s q).evalReal x) = phi q 3 ((a q).evalReal x) := by
    simpa only [x, eval_s_point, eval_a_point] using hphi
  have hout := (outputs_iff q κ ζ e x hphi').mp hg
  simpa only [x, eval_a_point, eval_root_point, eval_z_point, eval_error_point] using hout

end SingletonTransfer
