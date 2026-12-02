module

public import SingletonTransfer.Transforms.QuantitativeTernaryMassStability
public import SingletonTransfer.Transforms.TernaryRepairConditions

/-! The explicit crossing range and stability parameters from the
vertex--pair section of the manuscript. -/

@[expose] public section

namespace SingletonTransfer
open scoped BigOperators

noncomputable def manuscriptStabilityZ (q : ℕ) (ρ : ℝ) : ℝ := ρ^4/(256*(q : ℝ))
noncomputable def manuscriptStabilityEpsilon (q : ℕ) (ρ : ℝ) : ℝ := (manuscriptStabilityZ q ρ/16)^2

theorem manuscript_ternary_crossing_range (q : ℕ) (hq : 100 ≤ q)
    {a κ s : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1-κ) (hκ : 0 < κ)
    (hlarge : 20000 ≤ (q : ℝ)*κ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hcross : ternaryDegreeGap q a s=0) :
    99/100 ≤ s ∧ 0 ≤ 1-s ∧ 1-s ≤ 1/100 ∧
      1/(q : ℝ) ≤ (1-s)^2 ∧ (1-s)^2 ≤ 2/((q : ℝ)*κ) := by
  have hqR : (100 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hq0 : (0 : ℝ) < q := by linarith only [hqR]
  have hqκ : 0 < (q : ℝ)*κ := mul_pos hq0 hκ
  have hsinv0 : 0 ≤ s/(q : ℝ) := div_nonneg hs.1 hq0.le
  have hsinv : s/(q : ℝ) ≤ 1/100 := by
    apply (div_le_iff₀ hq0).mpr
    linarith only [hs.2,hqR]
  have hsinv1 : s/(q : ℝ) ≤ 1/(q : ℝ) := div_le_div_of_nonneg_right hs.2 hq0.le
  have heq : (1-a)*(1-s)^2=2*(s/(q : ℝ))*(1-s/(q : ℝ)) := by
    unfold ternaryDegreeGap at hcross
    rw [mul_div_assoc] at hcross
    nlinarith only [hcross]
  have hright : 2*(s/(q : ℝ))*(1-s/(q : ℝ)) ≤ 2/(q : ℝ) := by
    have ht : 2/(q : ℝ)=2*(1/(q : ℝ)) := by ring
    rw [ht]
    nlinarith only [hsinv1,sq_nonneg (s/(q : ℝ))]
  have hκmul : κ*(1-s)^2 ≤ (1-a)*(1-s)^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [ha]) (sq_nonneg _)
  have htupper : (1-s)^2 ≤ 2/((q : ℝ)*κ) := by
    have h := hκmul.trans (heq.le.trans hright)
    have h' : (1-s)^2 ≤ (2/(q : ℝ))/κ :=
      (le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using h)
    simpa only [div_div] using h'
  have htsq : (1-s)^2 ≤ 1/10000 := htupper.trans (by
    apply (div_le_iff₀ hqκ).mpr
    linarith only [hlarge])
  have ht0 : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  have ht1 : 1-s ≤ 1/100 := by nlinarith only [htsq,sq_nonneg ((1-s)-1/100)]
  have hs99 : 99/100 ≤ s := by linarith only [ht1]
  have hmul : 1 ≤ 2*s*(1-s/(q : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left (show 99/100 ≤ 1-s/(q : ℝ) by linarith only [hsinv])
      (show 0 ≤ 2*s by linarith only [hs.1])
    nlinarith only [h,hs99]
  have hscale : (q : ℝ)*((1-a)*(1-s)^2)=2*s*(1-s/(q : ℝ)) := by
    rw [heq]
    field_simp
  have hmain : 1 ≤ (q : ℝ)*(1-s)^2 := by
    have hnon := mul_nonneg (mul_nonneg hq0.le ha0) (sq_nonneg (1-s))
    nlinarith only [hscale,hmul,hnon]
  refine ⟨hs99,ht0,ht1,(div_le_iff₀ hq0).mpr ?_,htupper⟩
  simpa only [mul_comm] using hmain

theorem manuscript_phi_gt_shadow_base (q : ℕ) (hq : 5 ≤ q) {a : ℝ} (ha : 0 ≤ a) :
    1-3/(q : ℝ) < phi q 3 a := by
  have h := ternary_phi_zero_gap q hq
  have hm := phi_mono q 3 ha
  have hnon : 0 ≤ 6/(q : ℝ)^2 := by positivity
  linarith only [h,hm,hnon]

end SingletonTransfer
