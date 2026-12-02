module

public import SingletonTransfer.Regularity.GeneralEncodedBoundary
public import SingletonTransfer.Regularity.RationalRebalanceTolerance
public import SingletonTransfer.Regularity.RationalCardinalRefinement

/-! The exact rational profile-volume floor and source refinement cutoff. -/

@[expose] public section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators

def rationalProfileDensityFloor (t r : ℕ) (a : ℕ → ℕ) (σ : ℚ) : ℚ :=
  (1-σ)/(∏ j ∈ Finset.Icc 1 r, a j^t.choose j : ℕ)

theorem rationalProfileDensityFloor_cast (t r : ℕ) (a : ℕ → ℕ) (σ : ℚ) :
    (rationalProfileDensityFloor t r a σ : ℝ) = boundedProfileDensityFloor t r a σ := by
  simp only [rationalProfileDensityFloor,boundedProfileDensityFloor,card_profile,
    Fintype.card_fin,Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_natCast]

theorem rationalProfileDensityFloor_pos (t r : ℕ) (a : ℕ → ℕ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 r, 0 < a j) {σ : ℚ} (hσ : σ < 1) :
    0 < rationalProfileDensityFloor t r a σ := by
  apply (Rat.cast_pos (K := ℝ)).mp
  rw [rationalProfileDensityFloor_cast]
  exact boundedProfileDensityFloor_pos t r a ha1 ha (by exact_mod_cast hσ)

def rationalRawSourceTolerance (k c t : ℕ) (a : ℕ → ℕ) (σ γ : ℚ) : ℚ :=
  rationalCoarseRebalanceTolerance c (min (γ/2) (1/2))
    (rationalProfileDensityFloor t (k-1) a σ)

theorem rationalRawSourceTolerance_cast (k c t : ℕ) (a : ℕ → ℕ) (σ γ : ℚ) :
    (rationalRawSourceTolerance k c t a σ γ : ℝ) =
      coarseRebalanceTolerance c (min ((γ : ℝ)/2) (1/2))
        (boundedProfileDensityFloor t (k-1) a σ) := by
  simp only [rationalRawSourceTolerance,rationalCoarseRebalanceTolerance_cast,
    rationalProfileDensityFloor_cast,Rat.cast_min,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]

theorem rationalRawSourceTolerance_pos (k c t : ℕ) (a : ℕ → ℕ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 (k-1), 0 < a j)
    {σ γ : ℚ} (hσ : σ < 1) (hγ : 0 < γ) :
    0 < rationalRawSourceTolerance k c t a σ γ :=
  rationalCoarseRebalanceTolerance_pos c (lt_min (by positivity) (by norm_num))
    (rationalProfileDensityFloor_pos t (k-1) a ha1 ha hσ)

def rationalRankSourceBound (k c q t : ℕ) (a : ℕ → ℕ) (σ γ : ℚ) : ℕ :=
  rationalHierarchyFaceRefinementBound k t c q a (rationalRawSourceTolerance k c t a σ γ)

end SingletonTransfer.Regularity.ComplexPartition
