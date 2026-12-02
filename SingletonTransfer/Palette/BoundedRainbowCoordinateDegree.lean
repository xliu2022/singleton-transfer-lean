module

public import SingletonTransfer.Palette.RainbowDegreeConcentration

/-!
# Bounded rainbow palettes preserving minimum coordinate degree

The sample size is chosen before the palette and its weight. Every
supported degree lower bound then has a rainbow witness of that same
size, with a genuine homomorphism into the original palette.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open WeightedKernel

universe u

theorem exists_rainbow_degree_sample_size {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) :
    ∃ m : ℕ, max N 3 ≤ m ∧ 3 / (m : ℝ) ≤ ξ / 2 ∧
      3 * (m : ℝ) * Real.exp (-(m : ℝ) * ξ ^ 2 / 8) < 1 := by
  let a : ℝ := ξ ^ 2 / 8
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((max N 3 : ℕ) : ℝ) (max (6 / ξ) (6 / a ^ 2)))
  have hsize : (max N 3 : ℕ) < m := by
    exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hm
  have hcollision := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm
  have htail := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hm
  have hm0 : 0 < m := lt_of_le_of_lt (by omega : 0 ≤ max N 3) hsize
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  refine ⟨m, hsize.le, ?_, ?_⟩
  · have hmul := (div_lt_iff₀ hξ).mp hcollision
    apply (div_le_iff₀ hmR).mpr
    nlinarith only [hmul]
  · have hmul := (div_lt_iff₀ (sq_pos_of_pos ha)).mp htail
    have hscaled := mul_lt_mul_of_pos_right hmul hmR
    have hexp := Real.quadratic_le_exp_of_nonneg (mul_nonneg ha.le hmR.le)
    have hbound : 3 * (m : ℝ) < Real.exp (a * m) := by
      nlinarith only [hscaled, hexp, mul_pos ha hmR]
    have he : -(m : ℝ) * ξ ^ 2 / 8 = -(a * m) := by dsimp only [a]; ring
    rw [he, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr hbound

/-- Quantifiers are uniform in the source palette: `m` depends only on the
requested loss and the optional minimum size. -/
theorem exists_bounded_rainbow_coordinateDegree {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) :
    ∃ m : ℕ, max N 3 ≤ m ∧
      ∀ (V : Type u) [Fintype V] (P : Palette 3 V) (w : V → ℝ) (d : ℝ),
        IsProbabilityWeight w → P.CoordinateDegreeAtLeast w d →
        ∃ Q : Palette 3 (Fin m), Q.Rainbow ∧ Nonempty (Hom Q P) ∧
          Q.CoordinateDegreeAtLeast (uniformFinWeight m) (d - ξ) := by
  obtain ⟨m, hm, hcollision, hfailure⟩ := exists_rainbow_degree_sample_size hξ N
  refine ⟨m, hm, ?_⟩
  intro V _ P w d hw hd
  obtain ⟨σ, hσ⟩ := exists_sampledRainbow_coordinateDegree P hw (by omega) hd hξ.le
    hcollision hfailure
  exact ⟨sampledRainbow P σ, sampledRainbow_rainbow P σ, ⟨sampledRainbowHom P σ⟩, hσ⟩

/-- The same bounded sample preserves the actual optimum up to the chosen
loss. This form has no separate weighting premise. -/
theorem exists_bounded_rainbow_near_coordinateCapacity {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) :
    ∃ m : ℕ, max N 3 ≤ m ∧
      ∀ (V : Type u) [Fintype V] [Nonempty V] (P : Palette 3 V),
        ∃ Q : Palette 3 (Fin m), Q.Rainbow ∧ Nonempty (Hom Q P) ∧
          Q.CoordinateDegreeAtLeast (uniformFinWeight m) (coordinateDegreeCapacity P - ξ) := by
  obtain ⟨m, hm, hsample⟩ := exists_bounded_rainbow_coordinateDegree.{u} hξ N
  refine ⟨m, hm, ?_⟩
  intro V _ _ P
  obtain ⟨w, hw, hd⟩ := exists_coordinateDegreeAtLeast_capacity P
  exact hsample V P w (coordinateDegreeCapacity P) hw hd

end SingletonTransfer.Palette
