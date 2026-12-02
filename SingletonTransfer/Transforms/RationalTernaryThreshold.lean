module

public import SingletonTransfer.Transforms.RationalThresholdParameters
public import Mathlib.Data.Rat.Cast.Order

/-! Effective preservation of any prescribed rational ternary threshold. -/

@[expose] public section

namespace SingletonTransfer

def rationalTernaryParameter (a : ℚ) (N : ℕ) : ℕ :=
  ternaryThresholdParameter (1-a).num.natAbs (1-a).den (N+3)

def rationalTernaryImage (a : ℚ) (N : ℕ) : ℚ :=
  ternaryThresholdValue (1-a).num.natAbs (1-a).den (N+3)

theorem rationalTernaryParameter_ge (a : ℚ) (N : ℕ) :
    N ≤ rationalTernaryParameter a N ∧ 5 ≤ rationalTernaryParameter a N := by
  have h := ternaryThresholdParameter_lower (1-a).num.natAbs (1-a).den (N+3) (1-a).den_pos
  change N ≤ ternaryThresholdParameter _ _ _ ∧ 5 ≤ ternaryThresholdParameter _ _ _
  omega

/-- The displayed rational stationary point gives the actual global maximum. -/
theorem phi_ternaryThresholdParameter (A B l : ℕ) (hB : 0 < B)
    (hq : 5 ≤ ternaryThresholdParameter A B l) {a : ℚ}
    (ha : (A : ℚ)/B = 1-a) :
    phi (ternaryThresholdParameter A B l) 3 (a : ℝ) =
      (ternaryThresholdValue A B l : ℝ) := by
  let q := ternaryThresholdParameter A B l
  let u := ternaryThresholdRoot A B l
  let s : ℝ := (q : ℝ) * (u : ℝ)
  have hqpos : 0 < q := by omega
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hqpos)
  have hnonneg : (0 : ℚ) ≤ (A : ℚ)/B := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have haR : (a : ℝ) ≤ 1 := by
    have haQ : a ≤ 1 := by linarith
    exact_mod_cast haQ
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast ternaryThresholdRoot_nonneg A B l hB
  have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) hu0
  have hs1 : s < 1 := by
    dsimp [s, q, u]
    exact_mod_cast ternaryThresholdRoot_mass_lt_one A B l hB
  have hbalQ := ternaryThresholdRoot_equation A B l hB
  rw [ha] at hbalQ
  have hbal : (1-(a : ℝ)) * (1-(q : ℝ)*(u : ℝ))^2 =
      2*(u : ℝ)*(1-(u : ℝ)) := by exact_mod_cast hbalQ
  have hform : ternaryDegreeGap q (a : ℝ) s =
      2*(u : ℝ)*(1-(u : ℝ)) - (1-(a : ℝ))*(1-(q : ℝ)*(u : ℝ))^2 := by
    dsimp [ternaryDegreeGap, s]
    field_simp
  have hzero : ternaryDegreeGap q (a : ℝ) s = 0 := by rw [hform]; linarith only [hbal]
  have hdata : ternaryDataDegree q (a : ℝ) s = ternaryRootDegree q s := by
    rw [ternaryDegreeGap_eq q hqpos] at hzero
    exact sub_eq_zero.mp hzero
  have hphi := phi_eq_at_ternary_degree_crossing q hq haR ⟨hs0,hs1.le⟩ hzero
  rw [phiObjective_three_eq_degree_average q hqpos, hdata] at hphi
  have hroot : phi q 3 (a : ℝ) = ternaryRootDegree q s := by nlinarith only [hphi]
  change phi q 3 (a : ℝ) = _
  rw [hroot]
  change 1 - 2*s/q - ((q : ℝ)-2)*s^2/(q : ℝ)^2 =
    ((1-2*u-(q-2 : ℚ)*u^2 : ℚ) : ℝ)
  push_cast
  dsimp [s]
  field_simp

/-- The chosen q and the exact image are both ordinary computable definitions. -/
theorem rationalTernaryImage_spec (a : ℚ) (ha : a ≤ 1) (N : ℕ) :
    phi (rationalTernaryParameter a N) 3 (a : ℝ) = (rationalTernaryImage a N : ℝ) := by
  apply phi_ternaryThresholdParameter _ _ _ (1-a).den_pos (rationalTernaryParameter_ge a N).2
  have hn : 0 ≤ (1-a).num := Rat.num_nonneg.mpr (sub_nonneg.mpr ha)
  have hcast : ((1-a).num.natAbs : ℚ) = (1-a).num := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg hn)
  rw [hcast]
  exact (1-a).num_div_den

/-- Every rational input at most one has a rational Phi-image at an
effectively chosen parameter above any prescribed lower bound. -/
theorem exists_rational_ternary_threshold (a : ℚ) (ha : a ∈ Set.Icc (0 : ℚ) 1) (N : ℕ) :
    ∃ q : ℕ, N ≤ q ∧ 5 ≤ q ∧ ∃ b : ℚ, phi q 3 (a : ℝ) = (b : ℝ) :=
  ⟨rationalTernaryParameter a N, (rationalTernaryParameter_ge a N).1,
    (rationalTernaryParameter_ge a N).2, rationalTernaryImage a N,
    rationalTernaryImage_spec a ha.2 N⟩

end SingletonTransfer
