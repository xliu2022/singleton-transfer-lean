module

public import SingletonTransfer.Transforms.PhiInverse
public import SingletonTransfer.Transforms.TernaryDegreeBalance
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The manuscript's explicit radical inverse in uniformity three, for every q > 2. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

def ternaryInverseRoot (q : ℕ) (b : ℝ) : ℝ :=
  (Real.sqrt (1+((q : ℝ)-2)*(1-b))-1)/((q : ℝ)-2)

def ternaryRadicalInverse (q : ℕ) (b : ℝ) : ℝ :=
  1-2*ternaryInverseRoot q b*(1-ternaryInverseRoot q b)/
    (1-(q : ℝ)*ternaryInverseRoot q b)^2

theorem exists_ternary_inverse_root (q : ℕ) (hq : 2 < q) {a : ℝ} (ha : a ≤ 1) :
    ∃ u : ℝ, 0 ≤ u ∧ (q : ℝ)*u < 1 ∧
      phi q 3 a = 1-2*u-((q : ℝ)-2)*u^2 ∧
      (1-a)*(1-(q : ℝ)*u)^2 = 2*u*(1-u) := by
  obtain ⟨s,hs,hzero,hvalue,_⟩ :=
    exists_phi_inverse_parameter q 1 (by omega) (by omega) ha
  have hqpos : 0 < q := by omega
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hqpos
  have hqn : (q : ℝ) ≠ 0 := ne_of_gt hqr
  have hder := (hasDerivAt_phiObjective q 3 a s).unique
    (hasDerivAt_phiObjective_three_degreeGap q hqpos a s)
  have hgap : ternaryDegreeGap q a s = 0 := by
    change phiObjectiveSlope q 3 a s = 0 at hzero
    rw [hzero] at hder
    linarith only [hder]
  have heq : ternaryDataDegree q a s = ternaryRootDegree q s := by
    rw [ternaryDegreeGap_eq q hqpos] at hgap
    exact sub_eq_zero.mp hgap
  have hphi : phi q 3 a = phiObjective q 3 a s :=
    hvalue.trans (phiObjective_eq_rootInverseValue_of_stationary q 3 (by norm_num) hzero).symm
  have hroot : phi q 3 a = ternaryRootDegree q s := by
    rw [phiObjective_three_eq_degree_average q hqpos,heq] at hphi
    nlinarith only [hphi]
  let u := s/(q : ℝ)
  have hqu : (q : ℝ)*u = s := by dsimp [u]; field_simp
  refine ⟨u,div_nonneg hs.1 hqr.le,by rw [hqu]; exact hs.2,?_,?_⟩
  · rw [hroot]
    dsimp [ternaryRootDegree,u]
    ring
  · rw [hqu]
    dsimp [ternaryDegreeGap] at hgap
    dsimp [u]
    linear_combination -hgap

theorem ternaryRadicalInverse_phi (q : ℕ) (hq : 2 < q) {a : ℝ} (ha : a ≤ 1) :
    ternaryRadicalInverse q (phi q 3 a) = a := by
  obtain ⟨u,hu0,hqu,hvalue,hbal⟩ := exists_ternary_inverse_root q hq ha
  have hq2 : (0 : ℝ) < (q : ℝ)-2 := by
    have hqr : (2 : ℝ) < q := by exact_mod_cast hq
    linarith only [hqr]
  have hq2n : (q : ℝ)-2 ≠ 0 := ne_of_gt hq2
  have hnonneg : 0 ≤ 1+((q : ℝ)-2)*u := by positivity
  have hsquare : 1+((q : ℝ)-2)*(1-phi q 3 a) = (1+((q : ℝ)-2)*u)^2 := by
    rw [hvalue]
    ring
  have hroot : ternaryInverseRoot q (phi q 3 a) = u := by
    rw [ternaryInverseRoot,hsquare,Real.sqrt_sq hnonneg]
    apply (div_eq_iff hq2n).mpr
    ring
  have hden : (1-(q : ℝ)*u)^2 ≠ 0 := pow_ne_zero _ (ne_of_gt (sub_pos.mpr hqu))
  have hquot : 2*u*(1-u)/(1-(q : ℝ)*u)^2 = 1-a :=
    (div_eq_iff hden).mpr hbal.symm
  rw [ternaryRadicalInverse,hroot]
  rw [hquot]
  ring

theorem ternaryRadicalInverse_on_image (q : ℕ) (hq : 2 < q) {b : ℝ}
    (hb : ∃ a : ℝ, a ≤ 1 ∧ phi q 3 a = b) :
    phi q 3 (ternaryRadicalInverse q b) = b := by
  obtain ⟨a,ha,rfl⟩ := hb
  rw [ternaryRadicalInverse_phi q hq ha]

end SingletonTransfer
