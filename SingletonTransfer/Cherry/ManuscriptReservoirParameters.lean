module

public import SingletonTransfer.Cherry.ReservoirParameters

/-! # The manuscript's exact K, T and c constants -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

open WeightedKernel

def manuscriptSeedFloor (σ : ℝ) (m : ℕ) (s : ℝ) : ℝ := (1 - σ / 4)^m * s

def manuscriptCountFloor (σ : ℝ) (m E : ℕ) (s : ℝ) : ℝ :=
  (manuscriptSeedFloor σ m s / 2)^E / 2

theorem manuscriptSeedFloor_pos (m : ℕ) {s σ : ℝ} (hs : 0 < s) (hσ : σ < 1) :
    0 < manuscriptSeedFloor σ m s := by
  unfold manuscriptSeedFloor
  exact mul_pos (pow_pos (by linarith) _) hs

theorem manuscriptSeedFloor_le_one (m : ℕ) {s σ : ℝ}
    (hs : 0 ≤ s) (hsone : s ≤ 1) (hσ : 0 ≤ σ) (hσone : σ ≤ 1) :
    manuscriptSeedFloor σ m s ≤ 1 := by
  unfold manuscriptSeedFloor
  have h := mul_le_mul
    (pow_le_one₀ (by linarith : 0 ≤ 1 - σ / 4) (by linarith) : (1 - σ / 4)^m ≤ 1)
    hsone hs zero_le_one
  simpa only [one_mul] using h

theorem manuscriptCountFloor_pos (m E : ℕ) {s σ : ℝ} (hs : 0 < s) (hσ : σ < 1) :
    0 < manuscriptCountFloor σ m E s := by
  unfold manuscriptCountFloor
  exact div_pos (pow_pos (div_pos (manuscriptSeedFloor_pos m hs hσ) (by norm_num)) _) (by norm_num)

theorem exists_manuscript_reservoir_parameters (M H m E Q : ℕ) {s σ : ℝ}
    (hs : 0 < s) (hσ : 0 < σ) (hσone : σ < 1) :
    ∃ η ζ : ℝ, 0 < η ∧ η < ζ ∧ η ≤ σ/4 ∧ 3*(Q : ℝ)*ζ ≤ σ/4 ∧
      ∃ B : ℕ, 2 ≤ B ∧ (M : ℝ)*η ≤ manuscriptSeedFloor σ m s / 2 ∧
        (M : ℝ) * (η + (H : ℝ)*(Q : ℝ)*Real.sqrt (2/(B : ℝ)+4*η)) ≤
          manuscriptCountFloor σ m E s := by
  let L := manuscriptSeedFloor σ m s
  let C := (L/2)^E
  let ζ := σ/(24*((Q : ℝ)+1))
  let θ := C/(4*((M : ℝ)+1)*((H : ℝ)+1)*((Q : ℝ)+1))
  have hL : 0 < L := manuscriptSeedFloor_pos m hs hσone
  have hC : 0 < C := pow_pos (by positivity) _
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hsmall : 0 < min ζ (min (σ/4) (min (L/(2*((M : ℝ)+1)))
      (min (C/(4*((M : ℝ)+1))) (θ^2/8)))) := by positivity
  obtain ⟨η,hη,hbounds⟩ := exists_between hsmall
  obtain ⟨hηζ,hbounds⟩ := lt_min_iff.mp hbounds
  obtain ⟨hησ,hbounds⟩ := lt_min_iff.mp hbounds
  obtain ⟨hηL,hbounds⟩ := lt_min_iff.mp hbounds
  obtain ⟨hηC,hηθ⟩ := lt_min_iff.mp hbounds
  have hζeq : 24*((Q : ℝ)+1)*ζ = σ := by
    dsimp only [ζ]
    field_simp
  have hζsmall : 3*(Q : ℝ)*ζ ≤ σ/4 := by
    nlinarith only [hζeq, hζ, hσ]
  have hML : (M : ℝ)*η ≤ L/2 := by
    have h := (lt_div_iff₀ (show 0 < 2*((M : ℝ)+1) by positivity)).mp hηL
    nlinarith only [h,hη]
  have hMC : (M : ℝ)*η ≤ C/4 := by
    have h := (lt_div_iff₀ (show 0 < 4*((M : ℝ)+1) by positivity)).mp hηC
    nlinarith only [h,hη]
  obtain ⟨B,hB⟩ := exists_nat_gt (4/θ^2+2)
  have hBtwo : 2 ≤ B := by
    have hnonneg : 0 ≤ 4/θ^2 := by positivity
    have hBR : (2 : ℝ) < B := by linarith only [hB,hnonneg]
    exact (Nat.cast_lt.mp hBR).le
  have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hfrac : 2/(B : ℝ) ≤ θ^2/2 := by
    apply (div_le_iff₀ hBR).mpr
    have hbig : 4/θ^2 < (B : ℝ) := by linarith only [hB]
    have h := (div_lt_iff₀ (sq_pos_of_pos hθ)).mp hbig
    nlinarith only [h]
  have hsqrt : Real.sqrt (2/(B : ℝ)+4*η) ≤ θ := by
    apply (Real.sqrt_le_left hθ.le).mpr
    nlinarith only [hfrac,hηθ]
  have hθeq : 4*((M : ℝ)+1)*((H : ℝ)+1)*((Q : ℝ)+1)*θ = C := by
    dsimp only [θ]
    field_simp
  have hcoeff : (M : ℝ)*(H : ℝ)*(Q : ℝ) ≤
      ((M : ℝ)+1)*((H : ℝ)+1)*((Q : ℝ)+1) := by
    gcongr <;> linarith
  have hterm : (M : ℝ)*(H : ℝ)*(Q : ℝ)*θ ≤ C/4 := by
    have h := mul_le_mul_of_nonneg_right hcoeff hθ.le
    nlinarith only [h,hθeq]
  refine ⟨η,ζ,hη,hηζ,hησ.le,hζsmall,B,hBtwo,hML,?_⟩
  change (M : ℝ)*(η+(H : ℝ)*(Q : ℝ)*Real.sqrt (2/(B : ℝ)+4*η)) ≤ C/2
  have h := mul_le_mul_of_nonneg_left hsqrt
    (show 0 ≤ (M : ℝ)*(H : ℝ)*(Q : ℝ) by positivity)
  nlinarith only [h,hterm,hMC]


theorem manuscript_reservoir_power_lower (M m E m₀ a₀ e₀ : ℕ) {s σ w η : ℝ}
    (hs : 0 < s) (hsone : s ≤ 1) (hσ : 0 < σ) (hσone : σ < 1)
    (hw : 1 - σ / 4 ≤ w) (hm : m₀ ≤ m) (ha : a₀ ≤ M) (he : e₀ ≤ E)
    (hη : 0 ≤ η) (hloss : (M : ℝ) * η ≤ manuscriptSeedFloor σ m s / 2) :
    0 ≤ w^m₀*s-(a₀ : ℝ)*η ∧
      2*manuscriptCountFloor σ m E s ≤ (w^m₀*s-(a₀ : ℝ)*η)^e₀ := by
  have hL := manuscriptSeedFloor_pos m hs hσone
  have hLone := manuscriptSeedFloor_le_one m hs.le hsone hσ.le hσone.le
  have hb : 0 ≤ 1 - σ / 4 := by linarith
  have hb1 : 1 - σ / 4 ≤ 1 := by linarith
  have hp : (1 - σ / 4)^m ≤ w^m₀ :=
    (pow_le_pow_of_le_one hb hb1 hm).trans (pow_le_pow_left₀ hb hw m₀)
  have hseed : manuscriptSeedFloor σ m s ≤ w^m₀*s := mul_le_mul_of_nonneg_right hp hs.le
  have hmloss : (a₀ : ℝ)*η ≤ manuscriptSeedFloor σ m s / 2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hη).trans hloss
  have hbase : manuscriptSeedFloor σ m s / 2 ≤ w^m₀*s-(a₀ : ℝ)*η := by
    linarith only [hseed,hmloss]
  refine ⟨(by linarith only [hbase,hL]), ?_⟩
  have hpowers := (pow_le_pow_of_le_one (show 0 ≤ manuscriptSeedFloor σ m s / 2 by positivity)
    (show manuscriptSeedFloor σ m s / 2 ≤ 1 by linarith only [hLone]) he).trans
      (pow_le_pow_left₀ (show 0 ≤ manuscriptSeedFloor σ m s / 2 by positivity) hbase e₀)
  simpa only [manuscriptCountFloor, mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using hpowers

end SingletonTransfer.Cherry
