module

public import SingletonTransfer.Transforms.TernaryRepairConditions

/-! Explicit perturbation bounds for the available root-link mass. -/

@[expose] public section

namespace SingletonTransfer
open scoped BigOperators

theorem rootLinkAvailable_uniform_perturbation (q : ℕ) (hq : 1 ≤ q)
    {s δ : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (v : Fin q → ℝ) (hv : ∀ i, 0 ≤ v i) (hsum : ∑ i,v i ≤ 1)
    (hclose : ∀ i, |v i-s/(q : ℝ)| ≤ δ) (i : Fin q) :
    |rootLinkAvailable v i-ternaryRootDegree q s| ≤ 8*δ := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  let u : ℝ := s/(q : ℝ)
  have hu : 0 ≤ u := div_nonneg hs.1 hqR.le
  have hu1 : u ≤ 1 := (div_le_one hqR).mpr
    (hs.2.trans (by exact_mod_cast hq))
  have hv1 (j : Fin q) : v j ≤ 1 :=
    (Finset.single_le_sum (fun k _ => hv k) (Finset.mem_univ j)).trans hsum
  have hdiff (j : Fin q) : |v j^2-u^2| ≤ δ*(v j+u) := by
    have he : v j^2-u^2=(v j-u)*(v j+u) := by ring
    rw [he,abs_mul,abs_of_nonneg (add_nonneg (hv j) hu)]
    exact mul_le_mul_of_nonneg_right (hclose j) (add_nonneg (hv j) hu)
  have hsumdiff : |(∑ j,v j^2)-(∑ _j : Fin q,u^2)| ≤ 2*δ := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, |v j^2-u^2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, δ*(v j+u) := Finset.sum_le_sum fun j _ => hdiff j
      _ = δ*((∑ j,v j)+s) := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,sum_uniform_root_mass q hq0]
      _ ≤ 2*δ := by nlinarith only [hsum,hs.2,hδ]
  have hd := (hdiff i).trans (show δ*(v i+u) ≤ 2*δ by nlinarith only [hv1 i,hu1,hδ])
  have hi := abs_le.mp (hclose i)
  have hsquare := abs_le.mp hd
  have htotal := abs_le.mp hsumdiff
  rw [← rootLinkAvailable_uniform q hq0 s i]
  unfold rootLinkAvailable
  change |(1-2*v i+2*v i^2-(∑ j,v j^2))-
    (1-2*u+2*u^2-(∑ _j : Fin q,u^2))| ≤ 8*δ
  apply abs_le.mpr
  constructor <;> linarith only [hi.1,hi.2,hsquare.1,hsquare.2,htotal.1,htotal.2]

theorem two_block_exclusion_of_lower_masses (q : ℕ) (hq : 100 ≤ q)
    {v w β : ℝ} (hv : 19/(20*(q : ℝ)) ≤ v) (hw : 19/(20*(q : ℝ)) ≤ w)
    (hsum : v+w ≤ 1) (hβ : 1-3/(q : ℝ) < β) : (1-(v+w))^2 < β := by
  have hqR : (100 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hq0 : (0 : ℝ) < q := by linarith only [hqR]
  let u : ℝ := 1/(q : ℝ)
  have hu : 0 < u := div_pos zero_lt_one hq0
  have hu100 : u ≤ 1/100 := (div_le_iff₀ hq0).mpr (by linarith only [hqR])
  have hlower : 19/10*u ≤ v+w := by
    dsimp only [u]
    have he : 19/(20*(q : ℝ))=19/20*(1/(q : ℝ)) := by ring
    rw [he] at hv hw
    linarith only [hv,hw]
  have hsq : (1-(v+w))^2 ≤ (1-19/10*u)^2 := by
    apply (sq_le_sq₀ (sub_nonneg.mpr hsum) (by linarith only [hu100])).mpr
    linarith only [hlower]
  have hstrict : (1-19/10*u)^2 < 1-3*u := by
    have h := mul_pos hu (show 0 < 4/5-361/100*u by linarith only [hu100])
    nlinarith only [h]
  have he : 1-3*u=1-3/(q : ℝ) := by dsimp only [u]; ring
  exact hsq.trans_lt (hstrict.trans (he ▸ hβ))

theorem square_mass_lower_of_sqrt (q : ℕ) (hq : 0 < q) {w : ℝ}
    (hw : 1/(2*Real.sqrt (q : ℝ)) ≤ w) : 1/(4*(q : ℝ)) ≤ w^2 := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hl : 0 ≤ 1/(2*Real.sqrt (q : ℝ)) := by positivity
  have hsq := (sq_le_sq₀ hl (hl.trans hw)).mpr hw
  rw [div_pow,one_pow,mul_pow,Real.sq_sqrt hqR.le] at hsq
  norm_num only [Nat.reducePow] at hsq
  exact hsq

end SingletonTransfer
