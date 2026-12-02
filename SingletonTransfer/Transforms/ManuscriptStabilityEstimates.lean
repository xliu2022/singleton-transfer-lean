module

public import SingletonTransfer.Transforms.ManuscriptTernaryStability
public import SingletonTransfer.Transforms.RootLinkPerturbation

/-! Explicit estimates at the manuscript allowance `rho^4 / (256*q)`.
No compactness tolerance is substituted for the displayed allowance. -/

@[expose] public section

namespace SingletonTransfer
open scoped BigOperators

theorem manuscript_stability_small_parameters (q : ℕ) (hq : 100 ≤ q)
    {ρ : ℝ} (hρ : 0 < ρ) (hρq : ρ ≤ 1/(100*(q : ℝ))) :
    ρ ≤ 1 ∧ 0 < manuscriptStabilityZ q ρ ∧
      manuscriptStabilityZ q ρ ≤ ρ^2/256 ∧
      manuscriptStabilityZ q ρ ≤ ρ/256 := by
  have hqR : (100 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hq0 : (0 : ℝ) < q := by linarith only [hqR]
  have hq1 : (1 : ℝ) ≤ q := by linarith only [hqR]
  have hρQ := (le_div_iff₀ (by positivity : 0 < 100*(q : ℝ))).mp hρq
  have hρ1 : ρ ≤ 1 := by nlinarith only [hρQ,mul_nonneg (sub_nonneg.mpr hq1) hρ.le]
  have hρ2 : ρ^2 ≤ ρ := by nlinarith only [mul_nonneg hρ.le (sub_nonneg.mpr hρ1)]
  have hρ4 : ρ^4 ≤ ρ^2 := by
    have h := mul_le_mul hρ2 hρ2 (sq_nonneg ρ) hρ.le
    nlinarith only [h]
  have hρ4q : ρ^4 ≤ (q : ℝ)*ρ^2 :=
    hρ4.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg ρ)])
  have hz2 : manuscriptStabilityZ q ρ ≤ ρ^2/256 := by
    unfold manuscriptStabilityZ
    apply (div_le_iff₀ (by positivity : 0 < 256*(q : ℝ))).mpr
    nlinarith only [hρ4q]
  exact ⟨hρ1,by unfold manuscriptStabilityZ; positivity,hz2,
    hz2.trans (div_le_div_of_nonneg_right hρ2 (by norm_num))⟩

theorem sqrt_mass_lower_of_square (q : ℕ) (hq : 0 < q) {w : ℝ}
    (hw : 0 ≤ w) (hsq : 1/(4*(q : ℝ)) ≤ w^2) :
    1/(2*Real.sqrt (q : ℝ)) ≤ w := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  apply (sq_le_sq₀ (by positivity : 0 ≤ 1/(2*Real.sqrt (q : ℝ))) hw).mp
  rw [div_pow,one_pow,mul_pow,Real.sq_sqrt hqR.le]
  norm_num only [Nat.reducePow]
  exact hsq

theorem manuscript_stability_mass_estimates (q : ℕ) (hq : 100 ≤ q)
    {a s ρ z : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hcross : ternaryDegreeGap q a s=0)
    (hs99 : 99/100 ≤ s) (htsq : 1/(q : ℝ) ≤ (1-s)^2)
    (hρ : 0 < ρ) (hρq : ρ ≤ 1/(100*(q : ℝ)))
    (hz : 0 ≤ z) (hzsmall : z ≤ 3*manuscriptStabilityZ q ρ/16)
    (v : Fin q → ℝ) (hv : ∀ i, 0 ≤ v i) (hvsum : ∑ i,v i ≤ 1)
    (hroot : phi q 3 a-manuscriptStabilityZ q ρ ≤ ternaryRootDegree q (∑ i,v i))
    (hdata : phi q 3 a-manuscriptStabilityZ q ρ ≤
      1-(∑ i,v i^2)-(1-a)*(1-∑ i,v i)^2) :
    |(∑ i,v i)-s| ≤ ρ^2/16 ∧
      (∀ i, |v i-s/(q : ℝ)| ≤ ρ) ∧
      (∀ i, 98/(100*(q : ℝ)) ≤ v i) ∧
      1/(2*Real.sqrt (q : ℝ)) ≤ (1-z)*(1-∑ i,v i) ∧
      (∀ i, |(1-z)*v i-s/(q : ℝ)| ≤ 2*ρ) ∧
      dataLinkMixedAvailable v+(a-(q : ℝ)*ρ^2)*(1-∑ i,v i)^2 ≤
        phi q 3 a-manuscriptStabilityZ q ρ ∧
      (∀ i, rootLinkAvailable v i-(phi q 3 a-manuscriptStabilityZ q ρ) ≤
        (36*(q : ℝ)^2*ρ)*(1-∑ j,v j)^2) ∧
      ∀ i j, rootLinkAvailable v i-(phi q 3 a-manuscriptStabilityZ q ρ) ≤
        (27*(q : ℝ)^3*ρ)*v j*(1-∑ r,v r) := by
  have hq0 : 0 < q := by omega
  have hqR : (100 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  have hq1 : (1 : ℝ) ≤ q := by linarith only [hqR]
  obtain ⟨hρ1,hZ,hZ2,hZρ⟩ := manuscript_stability_small_parameters q hq hρ hρq
  have hzZ : z ≤ manuscriptStabilityZ q ρ := by linarith only [hzsmall,hZ]
  have hzρ : z ≤ ρ := by linarith only [hzZ,hZρ,hρ]
  have hzquarter : z ≤ 1/4 := by linarith only [hzZ,hZρ,hρ1]
  have hvone (i : Fin q) : v i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)).trans hvsum
  have hsum0 : 0 ≤ ∑ i,v i := Finset.sum_nonneg fun i _ => hv i
  obtain ⟨hdevsq,hvar0,hvar,hindividual⟩ := quantitative_ternary_mass_stability q (by omega)
    ha hs hcross v hv hvsum hroot hdata
  have hdev : |(∑ i,v i)-s| ≤ ρ^2/16 := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    have heq : 2*(q : ℝ)*manuscriptStabilityZ q ρ/3=ρ^4/384 := by
      unfold manuscriptStabilityZ
      field_simp
      ring
    rw [heq] at hdevsq
    nlinarith only [hdevsq,sq_nonneg (ρ^2)]
  have hvariance : (∑ i,v i^2)-(∑ i,v i)^2/(q : ℝ) ≤ ρ^2/4 := by
    linarith only [hvar,hdev,hZ2,sq_nonneg ρ]
  have hsingle (i : Fin q) : |v i-(∑ j,v j)/(q : ℝ)| ≤ ρ/2 := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith only [hindividual i,hvariance]
  have hclose (i : Fin q) : |v i-s/(q : ℝ)| ≤ ρ := by
    have htriangle := abs_add_le (v i-(∑ j,v j)/(q : ℝ))
      (((∑ j,v j)-s)/(q : ℝ))
    have heq : v i-(∑ j,v j)/(q : ℝ)+(((∑ j,v j)-s)/(q : ℝ))=
        v i-s/(q : ℝ) := by ring
    rw [heq,abs_div,abs_of_pos hqpos] at htriangle
    have hdiv : |(∑ j,v j)-s|/(q : ℝ) ≤ ρ/2 := by
      apply (div_le_iff₀ hqpos).mpr
      have hsmall : ρ^2 ≤ ρ := by nlinarith only [hρ,hρ1]
      have hmul := mul_le_mul_of_nonneg_right hq1 hρ.le
      nlinarith only [hdev,hsmall,hmul]
    linarith only [htriangle,hsingle i,hdiv]
  have hlower (i : Fin q) : 98/(100*(q : ℝ)) ≤ v i := by
    have ht := div_le_div_of_nonneg_right hs99 hqpos.le
    have heq : (99/100)/(q : ℝ)-1/(100*(q : ℝ))=98/(100*(q : ℝ)) := by ring
    rw [← heq]
    linarith only [ht,(abs_le.mp (hclose i)).1,hρq]
  have ht0 : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  have ht1 : 1-s ≤ 1 := by linarith only [hs.1]
  have htlower : 1/(q : ℝ) ≤ 1-s := by
    have htself : (1-s)^2 ≤ 1-s := by nlinarith only [ht0,ht1]
    exact htsq.trans htself
  have hρsq : ρ^2 ≤ ρ := by nlinarith only [hρ,hρ1]
  have hdevt : ρ^2/16 ≤ (1-s)/4 := by
    have hh : 1/(100*(q : ℝ))=(1/(q : ℝ))/100 := by ring
    rw [hh] at hρq
    linarith only [hρsq,hρq,htlower,ht0]
  have hd0 : 0 ≤ 1-∑ i,v i := sub_nonneg.mpr hvsum
  have hdt : 3/4*(1-s) ≤ 1-∑ i,v i := by
    linarith only [(abs_le.mp hdev).2,hdevt]
  have hw0 : 0 ≤ (1-z)*(1-∑ i,v i) := mul_nonneg (by linarith only [hzquarter]) hd0
  have hwt : (1-s)/2 ≤ (1-z)*(1-∑ i,v i) := by
    have h := mul_nonneg (show 0 ≤ 1/4-z by linarith only [hzquarter]) hd0
    nlinarith only [h,hdt,ht0]
  have hwsq : 1/(4*(q : ℝ)) ≤ ((1-z)*(1-∑ i,v i))^2 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ (1-s)/2) hw0).mpr hwt
    have heq : 1/(4*(q : ℝ))=(1/(q : ℝ))/4 := by ring
    rw [heq]
    nlinarith only [h,htsq]
  have hw := sqrt_mass_lower_of_square q hq0 hw0 hwsq
  have hdw : (1-z)*(1-∑ i,v i) ≤ 1-∑ i,v i := by nlinarith only [mul_nonneg hz hd0]
  have hdsq : 1/(4*(q : ℝ)) ≤ (1-∑ i,v i)^2 :=
    hwsq.trans ((sq_le_sq₀ hw0 hd0).mpr hdw)
  have hdweak : 1/(2*(q : ℝ)) ≤ 1-∑ i,v i := by
    have heq : 1/(2*(q : ℝ))=(1/(q : ℝ))/2 := by ring
    rw [heq]
    nlinarith only [hdt,htlower,ht0]
  have hrestored (i : Fin q) : |(1-z)*v i-s/(q : ℝ)| ≤ 2*ρ := by
    have h := abs_add_le (v i-s/(q : ℝ)) (-(z*v i))
    have heq : v i-s/(q : ℝ)+ -(z*v i)=(1-z)*v i-s/(q : ℝ) := by ring
    rw [heq,abs_neg,abs_of_nonneg (mul_nonneg hz (hv i))] at h
    have hzv := mul_le_mul_of_nonneg_left (hvone i) hz
    linarith only [h,hclose i,hzv,hzρ]
  have hdataBound : dataLinkMixedAvailable v+(a-(q : ℝ)*ρ^2)*(1-∑ i,v i)^2 ≤
      phi q 3 a-manuscriptStabilityZ q ρ := by
    have hB := (abs_le.mp (ternaryDataDegree_abs_sub_le q (by omega) ha
      ⟨hsum0,hvsum⟩ hs)).2
    rw [(ternary_degrees_eq_phi_at_crossing q (by omega) ha.2 hs hcross).2] at hB
    have hmul := mul_le_mul_of_nonneg_left hdsq (by positivity : 0 ≤ (q : ℝ)*ρ^2)
    have heq : (q : ℝ)*ρ^2*(1/(4*(q : ℝ)))=ρ^2/4 := by field_simp
    rw [heq] at hmul
    unfold ternaryDataDegree at hB
    unfold dataLinkMixedAvailable
    nlinarith only [hB,hvar0,hmul,hdev,hZ2,sq_nonneg ρ]
  have hrootBound (i : Fin q) :
      rootLinkAvailable v i-(phi q 3 a-manuscriptStabilityZ q ρ) ≤ 9*ρ := by
    have h := rootLinkAvailable_uniform_perturbation q (by omega) hs hρ.le v hv hvsum hclose i
    rw [(ternary_degrees_eq_phi_at_crossing q (by omega) ha.2 hs hcross).1] at h
    linarith only [(abs_le.mp h).2,hZρ,hρ]
  refine ⟨hdev,hclose,hlower,hw,hrestored,hdataBound,?_,?_⟩
  · intro i
    have h := mul_le_mul_of_nonneg_left hdsq (by positivity : 0 ≤ 36*(q : ℝ)^2*ρ)
    have heq : 36*(q : ℝ)^2*ρ*(1/(4*(q : ℝ)))=9*(q : ℝ)*ρ := by field_simp; ring
    rw [heq] at h
    have hqρ := mul_nonneg (sub_nonneg.mpr hq1) hρ.le
    nlinarith only [hrootBound i,h,hqρ]
  · intro i j
    have hvweak : 1/(2*(q : ℝ)) ≤ v j := by
      have heq : 1/(2*(q : ℝ))=(1/2)/(q : ℝ) := by ring
      have heq' : 98/(100*(q : ℝ))=(98/100)/(q : ℝ) := by ring
      rw [heq]
      rw [heq'] at hlower
      exact (div_le_div_of_nonneg_right (by norm_num : (1/2 : ℝ) ≤ 98/100) hqpos.le).trans (hlower j)
    have hmul := mul_le_mul hvweak hdweak (by positivity) (hv j)
    have h := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 27*(q : ℝ)^3*ρ)
    have heq : 27*(q : ℝ)^3*ρ*(1/(2*(q : ℝ))*(1/(2*(q : ℝ))))=
        27/4*(q : ℝ)*ρ := by field_simp; ring
    rw [heq] at h
    have hqρ := mul_le_mul_of_nonneg_right hqR hρ.le
    nlinarith only [hrootBound i,h,hqρ,hρ]

end SingletonTransfer
