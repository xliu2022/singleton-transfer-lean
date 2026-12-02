module

public import SingletonTransfer.Cherry.ReservoirCounting

/-!
# Reservoir parameters with the quantitative seed fixed before the alphabet

The positive final count depends only on the finite source bounds and seed.
Only the block size and observation precision depend on the evaluation alphabet.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

open WeightedKernel

def reservoirSeedFloor (M : ℕ) (s : ℝ) : ℝ := (3/4 : ℝ)^M * min s 1

def reservoirCountFloor (M E : ℕ) (s : ℝ) : ℝ := (reservoirSeedFloor M s / 2)^E / 2

theorem reservoirSeedFloor_pos (M : ℕ) {s : ℝ} (hs : 0 < s) :
    0 < reservoirSeedFloor M s := by
  unfold reservoirSeedFloor
  positivity

theorem reservoirSeedFloor_le_one (M : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    reservoirSeedFloor M s ≤ 1 := by
  unfold reservoirSeedFloor
  have h := mul_le_mul (pow_le_one₀ (show (0 : ℝ) ≤ 3/4 by norm_num) (by norm_num) :
      (3/4 : ℝ)^M ≤ 1) (min_le_right s 1) (le_min hs zero_le_one) zero_le_one
  simpa only [one_mul] using h

theorem reservoirCountFloor_pos (M E : ℕ) {s : ℝ} (hs : 0 < s) :
    0 < reservoirCountFloor M E s := by
  unfold reservoirCountFloor
  exact div_pos (pow_pos (div_pos (reservoirSeedFloor_pos M hs) (by norm_num)) _) (by norm_num)

theorem exists_reservoir_parameters (M H E Q : ℕ) {s σ : ℝ}
    (hs : 0 < s) (hσ : 0 < σ) :
    ∃ η ζ : ℝ, 0 < η ∧ η < ζ ∧ η ≤ σ/4 ∧ 3*(Q : ℝ)*ζ ≤ σ/4 ∧
      ∃ B : ℕ, 2 ≤ B ∧ (M : ℝ)*η ≤ reservoirSeedFloor M s / 2 ∧
        (M : ℝ) * (η + (H : ℝ)*(Q : ℝ)*Real.sqrt (2/(B : ℝ)+4*η)) ≤
          reservoirCountFloor M E s := by
  let L := reservoirSeedFloor M s
  let C := (L/2)^E
  let ζ := σ/(24*((Q : ℝ)+1))
  let θ := C/(4*((M : ℝ)+1)*((H : ℝ)+1)*((Q : ℝ)+1))
  have hL : 0 < L := reservoirSeedFloor_pos M hs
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

theorem reservoir_power_lower (M E m e : ℕ) {s w η : ℝ}
    (hs : 0 < s) (hw : (3/4 : ℝ) ≤ w) (hm : m ≤ M) (he : e ≤ E)
    (hη : 0 ≤ η) (hloss : (M : ℝ)*η ≤ reservoirSeedFloor M s / 2) :
    0 ≤ w^m*s-(m : ℝ)*η ∧
      2*reservoirCountFloor M E s ≤ (w^m*s-(m : ℝ)*η)^e := by
  have hL := reservoirSeedFloor_pos M hs
  have hLone := reservoirSeedFloor_le_one M hs.le
  have hp : (3/4 : ℝ)^M ≤ w^m :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans
      (pow_le_pow_left₀ (by norm_num) hw m)
  have hseed : reservoirSeedFloor M s ≤ w^m*s :=
    mul_le_mul hp (min_le_left s 1) (le_min hs.le zero_le_one)
      (pow_nonneg (by linarith only [hw]) _)
  have hmloss : (m : ℝ)*η ≤ reservoirSeedFloor M s / 2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hη).trans hloss
  have hbase : reservoirSeedFloor M s / 2 ≤ w^m*s-(m : ℝ)*η := by
    linarith only [hseed,hmloss]
  refine ⟨(by linarith only [hbase,hL]), ?_⟩
  have hpowers := (pow_le_pow_of_le_one (show 0 ≤ reservoirSeedFloor M s / 2 by positivity)
    (show reservoirSeedFloor M s / 2 ≤ 1 by linarith only [hLone]) he).trans
      (pow_le_pow_left₀ (show 0 ≤ reservoirSeedFloor M s / 2 by positivity) hbase e)
  simpa only [reservoirCountFloor, mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using hpowers

end SingletonTransfer.Cherry
