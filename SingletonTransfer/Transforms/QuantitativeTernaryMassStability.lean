module

public import SingletonTransfer.Transforms.TernaryMassUniqueness

/-! Explicit quadratic stability of the ternary root objective. These
estimates retain the manuscript's error parameter instead of selecting a
compactness tolerance. -/

@[expose] public section

namespace SingletonTransfer
open scoped BigOperators

theorem phiObjective_three_quadratic_gap (q : ℕ) (hq : 5 ≤ q)
    {a s t : ℝ} (ha : a ≤ 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hcross : ternaryDegreeGap q a t=0) :
    3/(2*(q : ℝ))*(s-t)^2 ≤ phi q 3 a-phiObjective q 3 a s := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  let u : ℝ := 1/(q : ℝ)
  have hu : 0 < u := div_pos zero_lt_one hqR
  have hu4 : u ≤ 1/4 := by
    apply (div_le_iff₀ hqR).mpr
    have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast (by omega : 4 ≤ q)
    linarith only [hq4]
  have hrest : 0 ≤ (1-a)*(3-s-2*t) :=
    mul_nonneg (sub_nonneg.mpr ha) (by linarith only [hs.2,ht.2])
  have hsum : s+2*t ≤ 3 := by linarith only [hs.2,ht.2]
  have hA : 3/2*u ≤ 3*u-2*(s+2*t)*u^2+(1-a)*(3-s-2*t) := by
    have h1 := mul_nonneg hu.le (show 0 ≤ 3/2-6*u by linarith only [hu4])
    have h2 := mul_nonneg (show 0 ≤ 3-s-2*t by linarith only [hsum]) (sq_nonneg u)
    nlinarith only [h1,h2,hrest]
  have hid : phiObjective q 3 a s-phiObjective q 3 a t +
      3*ternaryDegreeGap q a t*(s-t) =
        -(s-t)^2*(3*u-2*(s+2*t)*u^2+(1-a)*(3-s-2*t)) := by
    rw [phiObjective_three q hq0,phiObjective_three q hq0]
    unfold ternaryDegreeGap u
    ring
  rw [hcross] at hid
  have hmax := phi_eq_at_ternary_degree_crossing q hq ha ht hcross
  have hmul := mul_le_mul_of_nonneg_left hA (sq_nonneg (s-t))
  have he : 3/(2*(q : ℝ))=3/2*u := by dsimp only [u]; ring
  rw [he]
  nlinarith only [hid,hmax,hmul]

theorem ternaryDataDegree_abs_sub_le (q : ℕ) (hq : 1 ≤ q)
    {a s t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |ternaryDataDegree q a s-ternaryDataDegree q a t| ≤ 2*|s-t| := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let u : ℝ := 1/(q : ℝ)
  have hu : 0 ≤ u := (div_pos zero_lt_one hqR).le
  have hu1 : u ≤ 1 := (div_le_one hqR).mpr (by exact_mod_cast hq)
  have hsum0 : 0 ≤ s+t := add_nonneg hs.1 ht.1
  have hsum2 : s+t ≤ 2 := by linarith only [hs.2,ht.2]
  have huY : u*(s+t) ≤ 2 :=
    (mul_le_mul_of_nonneg_right hu1 hsum0).trans (by simpa only [one_mul] using hsum2)
  have hY : 0 ≤ 2-s-t := by linarith only [hsum2]
  have hbY : (1-a)*(2-s-t) ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_right (show 1-a ≤ 1 by linarith only [ha.1]) hY
    nlinarith only [hh,hsum0]
  have hco : |-(s+t)*u+(1-a)*(2-s-t)| ≤ 2 := by
    apply abs_le.mpr
    have h1 := mul_nonneg (sub_nonneg.mpr ha.2) hY
    have h2 := mul_nonneg hsum0 hu
    constructor <;> nlinarith only [huY,hbY,h1,h2]
  have he : ternaryDataDegree q a s-ternaryDataDegree q a t =
      (s-t)*(-(s+t)*u+(1-a)*(2-s-t)) := by
    unfold ternaryDataDegree u
    ring
  rw [he,abs_mul]
  exact (mul_le_mul_of_nonneg_left hco (abs_nonneg _)).trans_eq (mul_comm _ _)

theorem quantitative_ternary_mass_stability (q : ℕ) (hq : 5 ≤ q)
    {a t ε : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hcross : ternaryDegreeGap q a t=0)
    (v : Fin q → ℝ) (hv : ∀ i, 0 ≤ v i) (hvsum : ∑ i, v i ≤ 1)
    (hroot : phi q 3 a-ε ≤ ternaryRootDegree q (∑ i,v i))
    (hdata : phi q 3 a-ε ≤ 1-(∑ i,v i^2)-(1-a)*(1-∑ i,v i)^2) :
    ((∑ i,v i)-t)^2 ≤ 2*(q : ℝ)*ε/3 ∧
      0 ≤ (∑ i,v i^2)-(∑ i,v i)^2/(q : ℝ) ∧
      (∑ i,v i^2)-(∑ i,v i)^2/(q : ℝ) ≤ 2*|(∑ i,v i)-t|+ε ∧
      ∀ i, (v i-(∑ j,v j)/(q : ℝ))^2 ≤ (∑ j,v j^2)-(∑ j,v j)^2/(q : ℝ) := by
  let S : ℝ := ∑ i,v i
  let S₂ : ℝ := ∑ i,v i^2
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  have hS : S ∈ Set.Icc (0 : ℝ) 1 := ⟨Finset.sum_nonneg (fun i _ => hv i),hvsum⟩
  have hvariance : S^2/(q : ℝ) ≤ S₂ := sum_root_sq_ge q hq0 v
  have hB : phi q 3 a-ε ≤ ternaryDataDegree q a S := by
    unfold ternaryDataDegree
    change phi q 3 a-ε ≤ 1-S₂-(1-a)*(1-S)^2 at hdata
    linarith only [hvariance,hdata]
  have hobj : phi q 3 a-ε ≤ phiObjective q 3 a S := by
    have h1 := mul_le_mul_of_nonneg_left hroot hS.1
    have h2 := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hS.2)
    rw [phiObjective_three_eq_degree_average q hq0]
    change S*(phi q 3 a-ε) ≤ S*ternaryRootDegree q S at h1
    nlinarith only [h1,h2]
  have hgap := phiObjective_three_quadratic_gap q hq ha.2 hS ht hcross
  have hscaled : 3*(S-t)^2/(2*(q : ℝ)) ≤ ε := by
    have he : 3*(S-t)^2/(2*(q : ℝ))=3/(2*(q : ℝ))*(S-t)^2 := by ring
    rw [he]
    linarith only [hgap,hobj]
  have hdev : (S-t)^2 ≤ 2*(q : ℝ)*ε/3 := by
    have h := (div_le_iff₀ (show 0 < 2*(q : ℝ) by positivity)).mp hscaled
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
    nlinarith only [h]
  have hdataeq := (ternary_degrees_eq_phi_at_crossing q hq ha.2 ht hcross).2
  have hchange := (le_abs_self (ternaryDataDegree q a S-ternaryDataDegree q a t)).trans
    (ternaryDataDegree_abs_sub_le q (by omega) ha hS ht)
  rw [hdataeq] at hchange
  have hvarupper : S₂-S^2/(q : ℝ) ≤ 2*|S-t|+ε := by
    unfold ternaryDataDegree at hchange
    change phi q 3 a-ε ≤ 1-S₂-(1-a)*(1-S)^2 at hdata
    linarith only [hdata,hchange]
  refine ⟨hdev,sub_nonneg.mpr hvariance,hvarupper,?_⟩
  intro i
  have hsingle := Finset.single_le_sum (fun j _ => sq_nonneg (v j-S/(q : ℝ)))
    (Finset.mem_univ i)
  rw [sum_centered_root_squares q hq0 v] at hsingle
  exact hsingle

end SingletonTransfer
