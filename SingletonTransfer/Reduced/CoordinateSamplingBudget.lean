module

public import SingletonTransfer.Reduced.ConditionalSampleConstraints

/-!
# A class-size independent budget for coordinate-degree sampling

The exceptional-color allowance may depend on the sample length. An
exponential tail still dominates the resulting linear polynomial factor,
so both parameters are fixed before any desired number of surviving indices.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Reduced.Sampling

theorem exists_length_mul_exp_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ t : ℕ, 0 < t ∧ (t : ℝ) * Real.exp (-a * t) ≤ b := by
  obtain ⟨t, ht⟩ := exists_nat_gt (max 0 (2 / (a ^ 2 * b)))
  have htR : (0 : ℝ) < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hsize := lt_of_le_of_lt (le_max_right _ _) ht
  have hmul := (div_lt_iff₀ (mul_pos (sq_pos_of_pos ha) hb)).mp hsize
  have hscaled := mul_lt_mul_of_pos_right hmul htR
  have hexp := Real.quadratic_le_exp_of_nonneg (mul_nonneg ha.le htR.le)
  have hexpb := mul_le_mul_of_nonneg_left hexp hb.le
  have hbound : (t : ℝ) ≤ b * Real.exp (a * t) := by
    nlinarith only [hscaled, hexpb, mul_pos ha htR, hb]
  refine ⟨t, Nat.cast_pos.mp htR, ?_⟩
  rw [show -a * (t : ℝ) = -(a * t) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hbound

def coordinateSamplingBudget (r t : ℕ) (δ η : ℝ) : Prop :=
  (3 * (r + 1 : ℕ) ^ 3 * t : ℕ) * Real.exp (-2 * δ ^ 2 * t) +
    (3 * (r + 1 : ℕ) ^ 3 : ℕ) * (Real.exp (-2 * δ ^ 2 * t) / η) +
    ((r + 1 : ℕ) ^ 3 : ℕ) * t * ((r : ℝ) * η) ≤ 1 / 9

/-- A positive length and exceptional-color allowance satisfying all three
families of constraints exist before the index-set size is prescribed. -/
theorem exists_coordinate_sampling_parameters (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧ ∃ η : ℝ, 0 < η ∧ coordinateSamplingBudget r t δ η := by
  let R : ℝ := r + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  obtain ⟨t, ht, htail⟩ := exists_length_mul_exp_le
    (by positivity : 0 < 2 * δ ^ 2)
    (by positivity : 0 < 1 / (10000 * R ^ 7))
  let η : ℝ := 1 / (100 * R ^ 4 * t)
  have hη : 0 < η := by dsimp only [η]; positivity
  refine ⟨t, ht, η, hη, ?_⟩
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hRne : R ≠ 0 := hR.ne'
  have htne : (t : ℝ) ≠ 0 := htR.ne'
  let E : ℝ := Real.exp (-2 * δ ^ 2 * t)
  have hE : 0 ≤ E := Real.exp_nonneg _
  rw [show -(2 * δ ^ 2) * (t : ℝ) = -2 * δ ^ 2 * t by ring] at htail
  change (t : ℝ) * E ≤ 1 / (10000 * R ^ 7) at htail
  have hprod : R ^ 7 * ((t : ℝ) * E) ≤ 1 / 10000 := by
    have h := mul_le_mul_of_nonneg_left htail (pow_nonneg hR.le 7)
    have he : R ^ 7 * (1 / (10000 * R ^ 7)) = 1 / 10000 := by field_simp
    rwa [he] at h
  have hpowers : R ^ 3 ≤ R ^ 7 := pow_le_pow_right₀ hR1 (by decide : 3 ≤ 7)
  have hfirst : 3 * R ^ 3 * (t : ℝ) * E ≤ 3 / 10000 := by
    have h := mul_le_mul_of_nonneg_right hpowers (mul_nonneg htR.le hE)
    nlinarith only [h, hprod]
  have hsecond : 3 * R ^ 3 * (E / η) ≤ 3 / 100 := by
    have he : 3 * R ^ 3 * (E / η) = 300 * (R ^ 7 * ((t : ℝ) * E)) := by
      dsimp only [η]
      field_simp
      ring
    rw [he]
    linarith only [hprod]
  have hthird : R ^ 3 * (t : ℝ) * ((r : ℝ) * η) ≤ 1 / 100 := by
    have he : R ^ 3 * (t : ℝ) * ((r : ℝ) * η) = (r : ℝ) / (100 * R) := by
      dsimp only [η]
      field_simp
    rw [he]
    apply (div_le_iff₀ (by positivity : 0 < 100 * R)).mpr
    dsimp only [R]
    linarith
  unfold coordinateSamplingBudget
  push_cast
  change 3 * R ^ 3 * (t : ℝ) * E + 3 * R ^ 3 * (E / η) +
    R ^ 3 * (t : ℝ) * ((r : ℝ) * η) ≤ 1 / 9
  linarith only [hfirst, hsecond, hthird]

end SingletonTransfer.Reduced.Sampling
