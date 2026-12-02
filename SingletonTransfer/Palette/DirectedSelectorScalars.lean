module

public import SingletonTransfer.Palette.ExplicitShadowSelectorParameters

/-! The stated polynomial lower bound for q supplies every directed selector scalar. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

def directedGuardDeficit (q : ℕ) : ℝ := 2/(2*(q : ℝ)+1)

def directedClosureError (q : ℕ) : ℝ := (directedGuardDeficit q)^2/100

structure DirectedSelectorScalars (q h : ℕ) : Prop where
  deficit_pos : 0 < directedGuardDeficit q
  deficit_small : directedGuardDeficit q < 1/8388608
  deficit_sixteenth : directedGuardDeficit q ≤ 1/16
  error_pos : 0 < directedClosureError q
  root_capacity : (q : ℝ)*directedGuardDeficit q < 1
  total_capacity : (q : ℝ)*(directedGuardDeficit q+directedClosureError q) < 1
  coverage : 2*shadowSelectorEta h+(q : ℝ)*directedClosureError q < 1/4
  section_error : 4*directedClosureError q < 3*directedGuardDeficit q/50
  data_lift : (h : ℝ)*(8*(104*shadowSelectorEta h+2*(q : ℝ)*directedClosureError q)+
    136*directedGuardDeficit q) < 1/2
  length_three : 3 ≤ shadowSelectorLength h
  length_twice : 2*h ≤ shadowSelectorLength h
  clique_budget : 6*(shadowSelectorLength h : ℝ)*((shadowSelectorLength h).choose 3 : ℝ)*
    (2*directedGuardDeficit q) < 1
  data_mass : ((h : ℝ)-1)/shadowSelectorLength h ≤ shadowSelectorEta h

theorem directed_selector_scalars {q h : ℕ} (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q) :
    DirectedSelectorScalars q h := by
  obtain ⟨hqbig,_,hqlinear,_⟩ := shadowSelector_q_bounds hh hq
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2^100) hqbig
  have hhpos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  let r := directedGuardDeficit q
  let ξ := directedClosureError q
  let η := shadowSelectorEta h
  have hr : 0 < r := by dsimp only [r,directedGuardDeficit]; positivity
  have hξ : 0 < ξ := by change 0 < r^2/100; positivity
  have hη : 0 < η := shadowSelectorEta_pos hh
  have hre : (q : ℝ)*r = 1-r/2 := by
    dsimp only [r,directedGuardDeficit]
    field_simp
    ring
  have hqr : (q : ℝ)*r < 1 := by linarith only [hre,hr]
  have hrq : r ≤ 1/(q : ℝ) := (le_div_iff₀ hqpos).mpr (by linarith only [hqr])
  have hrsmall : r < 1/8388608 := by
    have hh' := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2^100) hqbig
    exact (hrq.trans hh').trans_lt (by norm_num)
  have hr16 : r ≤ 1/16 := by linarith only [hrsmall]
  have hrη : r ≤ η/20000 := by
    have hden : 20000*(2 : ℝ)^20*h ≤ q :=
      (mul_le_mul_of_nonneg_right (by norm_num : 20000*(2 : ℝ)^20 ≤ 2^90) hhpos.le).trans hqlinear
    have hh' := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 20000*(2 : ℝ)^20*h) hden
    have he : 1/(20000*(2 : ℝ)^20*h) = η/20000 := by dsimp only [η,shadowSelectorEta]; ring
    exact (hrq.trans hh').trans_eq he
  have hqξ : (q : ℝ)*ξ ≤ r/100 := by
    have hm := mul_le_mul_of_nonneg_right hqr.le hr.le
    change (q : ℝ)*(r^2/100) ≤ r/100
    nlinarith only [hm]
  have hcap : (q : ℝ)*(r+ξ) < 1 := by
    rw [mul_add,hre]
    linarith only [hqξ,hr]
  have hηsmall : η ≤ 1/(2 : ℝ)^20 := shadowSelectorEta_le hh
  have hcover : 2*η+(q : ℝ)*ξ < 1/4 := by
    norm_num at hηsmall
    linarith only [hηsmall,hqξ,hrsmall]
  have hsec : 4*ξ < 3*r/50 := by
    have hm := mul_le_mul_of_nonneg_right hr16 hr.le
    change 4*(r^2/100) < 3*r/50
    nlinarith only [hm,hr]
  have hdata : (h : ℝ)*(8*(104*η+2*(q : ℝ)*ξ)+136*r) < 1/2 := by
    have hsmall : 8*(104*η+2*(q : ℝ)*ξ)+136*r ≤ 833*η := by
      linarith only [hqξ,hrη,hη]
    have he : (h : ℝ)*η = 1/(2 : ℝ)^20 := by
      dsimp only [η,shadowSelectorEta]
      field_simp
    have hm := mul_le_mul_of_nonneg_left hsmall hhpos.le
    nlinarith only [hm,he]
  let S := explicitShadowSelectorParameters hh hq
  have hT3 : 3 ≤ shadowSelectorLength h := S.length_three
  have hT2 : 2*h ≤ shadowSelectorLength h := by
    have hpow : h ≤ h^2 := by simpa only [pow_one] using pow_le_pow_right₀ hh (show 1 ≤ 2 by decide)
    exact (Nat.mul_le_mul_left 2 hpow).trans
      (Nat.mul_le_mul_right (h^2) (by norm_num : 2 ≤ 2^20))
  have hclique : 6*(shadowSelectorLength h : ℝ)*((shadowSelectorLength h).choose 3 : ℝ)*(2*r) < 1 := by
    have hh' : 2*r ≤ 3/(q : ℝ) := by
      have hp : 0 ≤ 1/(q : ℝ) := by positivity
      rw [show 3/(q : ℝ) = 3*(1/(q : ℝ)) by ring]
      linarith only [hrq,hp]
    have hm := mul_le_mul_of_nonneg_left hh'
      (by positivity : 0 ≤ 6*(shadowSelectorLength h : ℝ)*((shadowSelectorLength h).choose 3 : ℝ))
    exact hm.trans_lt S.clique_small
  exact ⟨hr,hrsmall,hr16,hξ,hqr,hcap,hcover,hsec,hdata,hT3,hT2,hclique,S.data_small⟩

end SingletonTransfer.Palette
