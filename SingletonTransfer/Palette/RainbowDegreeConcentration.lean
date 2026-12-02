module

public import SingletonTransfer.Palette.RainbowDegreeExpectation
public import SingletonTransfer.Palette.RainbowDegreeInfluence
public import SingletonTransfer.Probability.FixedWeightMeans
public import SingletonTransfer.Probability.FiniteBoundedDifferences

/-!
# Uniformly bounded rainbow witnesses for minimum coordinate degree

Condition on a sampled color, apply bounded differences to the remaining
section statistic, and mix the conditional laws. The union has only `3m`
events, regardless of the size of the original palette.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {m : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

theorem sampledSectionValue_lower_tail (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (s : Fin 3) (j : Fin m) (c : V)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (∑ σ : Fin m → V, if sampledSectionValue P s j c σ -
      mean (piWeight (fun _ : Fin m => w)) (sampledSectionValue P s j c) ≤ -(ξ / 2)
      then ∏ i, w (σ i) else 0) ≤ Real.exp (-(m : ℝ) * ξ ^ 2 / 8) := by
  classical
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hbudget : (m : ℝ) / 4 * ∑ _i : Fin m, (2 / (m : ℝ)) ^ 2 ≤ 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    field_simp
    norm_num
  have htail := Probability.bounded_differences_lower_tail_weighted w hw
    (sampledSectionValue P s j c) (fun _ : Fin m => 2 / (m : ℝ))
    (fun i σ a => sampledSectionValue_bounded_difference P s j i c a σ)
    (ξ / 2) ((m : ℝ) / 4) (by positivity) hbudget
  have hexp : -2 * (ξ / 2) ^ 2 * ((m : ℝ) / 4) = -(m : ℝ) * ξ ^ 2 / 8 := by ring
  rw [hexp] at htail
  simpa only [mean, piWeight, mul_comm] using htail

theorem fixed_sampledRainbow_degree_bad_mass (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hm : 2 ≤ m) {d ξ : ℝ}
    (hd : P.CoordinateDegreeAtLeast w d) (hξ : 0 ≤ ξ)
    (hcollision : 3 / (m : ℝ) ≤ ξ / 2) (s : Fin 3) (j : Fin m) {c : V}
    (hc : 0 < w c) :
    mean (fixedWeight w j c) (fun σ =>
      if conditionalDegree (sampledRainbow P σ) (uniformFinWeight m) s j ≤ d - ξ
      then 1 else 0) ≤ Real.exp (-(m : ℝ) * ξ ^ 2 / 8) := by
  classical
  have hmean := mean_sampledSectionValue_lower P hw hm hd s j hc
  have htail := sampledSectionValue_lower_tail P hw s j c hξ
  rw [mean, sum_fixedWeight_mul_update hw]
  simp only [← sampledSectionValue_eq_fixed_degree, mul_ite, mul_one, mul_zero]
  apply le_trans ?_ htail
  apply Finset.sum_le_sum
  intro σ _
  by_cases hbad : sampledSectionValue P s j c σ ≤ d - ξ
  · have hlow : sampledSectionValue P s j c σ -
        mean (piWeight (fun _ : Fin m => w)) (sampledSectionValue P s j c) ≤ -(ξ / 2) := by
      linarith only [hmean, hcollision, hbad]
    simp only [hbad, hlow, ↓reduceIte, le_refl]
  · simp only [hbad, ↓reduceIte]
    split_ifs
    · exact Finset.prod_nonneg (fun i _ => hw.1 (σ i))
    · exact le_rfl

theorem sampledRainbow_degree_bad_mass (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hm : 2 ≤ m) {d ξ : ℝ}
    (hd : P.CoordinateDegreeAtLeast w d) (hξ : 0 ≤ ξ)
    (hcollision : 3 / (m : ℝ) ≤ ξ / 2) (s : Fin 3) (j : Fin m) :
    (∑ σ : Fin m → V,
      if conditionalDegree (sampledRainbow P σ) (uniformFinWeight m) s j ≤ d - ξ
      then ∏ i, w (σ i) else 0) ≤ Real.exp (-(m : ℝ) * ξ ^ 2 / 8) := by
  classical
  have he : (∑ σ : Fin m → V,
      if conditionalDegree (sampledRainbow P σ) (uniformFinWeight m) s j ≤ d - ξ
      then ∏ i, w (σ i) else 0) =
      mean (piWeight (fun _ : Fin m => w)) (fun σ =>
        if conditionalDegree (sampledRainbow P σ) (uniformFinWeight m) s j ≤ d - ξ
        then 1 else 0) := by
    simp only [mean, piWeight, mul_ite, mul_one, mul_zero]
  rw [he, ← mean_fixedWeight_mixture w j]
  calc
    _ ≤ ∑ c, w c * Real.exp (-(m : ℝ) * ξ ^ 2 / 8) := by
      apply Finset.sum_le_sum
      intro c _
      by_cases hc : 0 < w c
      · exact mul_le_mul_of_nonneg_left
          (fixed_sampledRainbow_degree_bad_mass P hw hm hd hξ hcollision s j hc) (hw.1 c)
      · have hz : w c = 0 := (le_of_not_gt hc).antisymm (hw.1 c)
        simp only [hz, zero_mul, le_refl]
    _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]

/-- A single actual rainbow sample simultaneously retains every coordinate
lower bound. The cardinality condition has no dependence on the source
palette or its number of colors. -/
theorem exists_sampledRainbow_coordinateDegree (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hm : 2 ≤ m) {d ξ : ℝ}
    (hd : P.CoordinateDegreeAtLeast w d) (hξ : 0 ≤ ξ)
    (hcollision : 3 / (m : ℝ) ≤ ξ / 2)
    (hfailure : 3 * (m : ℝ) * Real.exp (-(m : ℝ) * ξ ^ 2 / 8) < 1) :
    ∃ σ : Fin m → V,
      (sampledRainbow P σ).CoordinateDegreeAtLeast (uniformFinWeight m) (d - ξ) := by
  classical
  let bad (a : Fin 3 × Fin m) : Set (Fin m → V) :=
    {σ | conditionalDegree (sampledRainbow P σ) (uniformFinWeight m) a.1 a.2 ≤ d - ξ}
  have hbad (a : Fin 3 × Fin m) :
      (∑ σ, if σ ∈ bad a then ∏ i, w (σ i) else 0) ≤
        Real.exp (-(m : ℝ) * ξ ^ 2 / 8) :=
    sampledRainbow_degree_bad_mass P hw hm hd hξ hcollision a.1 a.2
  have htotal : (Fintype.card (Fin 3 × Fin m) : ℝ) *
      Real.exp (-(m : ℝ) * ξ ^ 2 / 8) < 1 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] using hfailure
  obtain ⟨σ, hσ⟩ := Probability.exists_forall_of_weighted_tail_lt_one w hw bad hbad htotal
  refine ⟨σ, fun s j _ => ?_⟩
  exact (lt_of_not_ge (hσ (s, j))).le

end SingletonTransfer.Palette
