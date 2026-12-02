module

public import SingletonTransfer.Density.CofaceLinkInfluence
public import SingletonTransfer.Probability.FixedWeightMeans
public import SingletonTransfer.Probability.FiniteBoundedDifferences

/-!
# Conditional link concentration for ternary palettes

Fixing the color of one pair leaves at most `2n` influential pair colors,
each changing the link count by at most one. The resulting exponential
tail and the exact degree lower bound control the expected positive link
deficit. Mixing the prescribed pair color gives the same bound for the
original independent coloring, including zero-weight colors.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {n : ℕ} {C : Type u} [Fintype C] [DecidableEq C]

theorem fixed_cofaceLink_lower_tail (P : Palette 3 C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (hn : 0 < n)
    (b : Face 2 (Fin n)) (A : Finset (Fin n)) (c : C) {ε : ℝ} (hε : 0 ≤ ε) :
    let f := fun χ : Face 2 (Fin n) → C =>
      (((P.graphOfFaceColours (Function.update χ b c)).cofaceLink b A).card : ℝ)
    (∑ χ, if f χ - mean (piWeight (fun _ : Face 2 (Fin n) => w)) f ≤ -(ε * n)
      then ∏ q, w (χ q) else 0) ≤ Real.exp (-ε ^ 2 * n) := by
  intro f
  let costs : Face 2 (Fin n) → ℝ :=
    fun q => if q ∈ KGraph.cofaceInfluenceFaces (by decide : 0 < 3) b then 1 else 0
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB : 0 < (2 : ℝ) * n := by positivity
  have hsum : (∑ q, (costs q) ^ 2) ≤ (2 : ℝ) * n := by
    calc
      _ = ((KGraph.cofaceInfluenceFaces (by decide : 0 < 3) b).card : ℝ) := by
        simp only [costs, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)]
        rw [Finset.sum_ite_mem_eq]
        simp
      _ ≤ _ := by
        have h : (KGraph.cofaceInfluenceFaces (by decide : 0 < 3) b).card ≤ 2 * n := by
          simpa only [Nat.reduceSub, Fintype.card_fin] using
            KGraph.card_cofaceInfluenceFaces_le (by decide : 0 < 3) b
        exact_mod_cast h
  have hbudget : ((2 : ℝ) * n)⁻¹ * ∑ q, (costs q) ^ 2 ≤ 1 := by
    calc
      _ ≤ ((2 : ℝ) * n)⁻¹ * ((2 : ℝ) * n) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hB.le)
      _ = 1 := inv_mul_cancel₀ hB.ne'
  have hchange (q : Face 2 (Fin n)) (χ : Face 2 (Fin n) → C) (a : C) :
      |f χ - f (Function.update χ q a)| ≤ costs q :=
    fixed_cofaceLink_bounded_difference P (by decide) χ b q A a c
  have ht := Probability.bounded_differences_lower_tail_weighted w hw f costs hchange
    (ε * n) (((2 : ℝ) * n)⁻¹) (mul_nonneg hε hnR.le) hbudget
  have hexp : -2 * (ε * n) ^ 2 * (((2 : ℝ) * n)⁻¹) = -ε ^ 2 * n := by
    field_simp
  rw [hexp] at ht
  simpa only [mean, piWeight, mul_comm] using ht

theorem fixed_mean_cofaceLink_deficit_le (P : Palette 3 C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (hn : 0 < n) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hd : P.CoordinateDegreeAtLeast w d)
    (b : Face 2 (Fin n)) (A : Finset (Fin n)) {c : C} (hc : 0 < w c)
    {ε : ℝ} (hε : 0 ≤ ε) :
    mean (fixedWeight w b c) (fun χ =>
      max 0 (d * A.card - ((P.graphOfFaceColours χ).cofaceLink b A).card)) ≤
        2 + ε * n + n * Real.exp (-ε ^ 2 * n) := by
  let f := fun χ : Face 2 (Fin n) → C =>
    (((P.graphOfFaceColours (Function.update χ b c)).cofaceLink b A).card : ℝ)
  let μ := piWeight (fun _ : Face 2 (Fin n) => w)
  have hμ := isProbabilityWeight_pi (fun _ : Face 2 (Fin n) => hw)
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmean : d * A.card ≤ mean μ f + 2 := by
    have h := fixed_mean_cofaceLink_lower P (by decide) hw hd0 hd1 hd b A hc
    rw [sum_fixedWeight_mul_update hw] at h
    simpa only [μ, f, mean, piWeight, Nat.reduceSub, Nat.cast_ofNat,
      sub_le_iff_le_add] using h
  have hcap : d * A.card ≤ (n : ℝ) := by
    have hcard : (A.card : ℝ) ≤ n := by
      exact_mod_cast (show A.card ≤ n by simpa only [Fintype.card_fin] using Finset.card_le_univ A)
    have hmul := mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg A.card)
    linarith only [hcard, hmul]
  have htail := fixed_cofaceLink_lower_tail P hw hn b A c hε
  have hresult := mean_positive_shortfall_le_of_lower_tail hμ f
    (fun χ => Nat.cast_nonneg _) (L := 2) (t := ε * n) (B := n)
    (by positivity) hnR hcap hmean htail
  have he : mean (fixedWeight w b c) (fun χ =>
      max 0 (d * A.card - ((P.graphOfFaceColours χ).cofaceLink b A).card)) =
      mean μ (fun χ => max 0 (d * A.card - f χ)) := by
    exact sum_fixedWeight_mul_update hw b c _
  rw [he]
  exact hresult

/-- The original, unconditioned pair-color experiment obeys the same
expected shortfall bound at every fixed pair and vertex set. -/
theorem mean_cofaceLink_deficit_le (P : Palette 3 C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (hn : 0 < n) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hd : P.CoordinateDegreeAtLeast w d)
    (b : Face 2 (Fin n)) (A : Finset (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    mean (piWeight (fun _ : Face 2 (Fin n) => w)) (fun χ =>
      max 0 (d * A.card - ((P.graphOfFaceColours χ).cofaceLink b A).card)) ≤
        2 + ε * n + n * Real.exp (-ε ^ 2 * n) := by
  rw [← mean_fixedWeight_mixture w b]
  calc
    _ ≤ ∑ c, w c * (2 + ε * n + n * Real.exp (-ε ^ 2 * n)) := by
      apply Finset.sum_le_sum
      intro c _
      by_cases hc : 0 < w c
      · exact mul_le_mul_of_nonneg_left
          (fixed_mean_cofaceLink_deficit_le P hw hn hd0 hd1 hd b A hc hε) (hw.1 c)
      · have hz : w c = 0 := (le_of_not_gt hc).antisymm (hw.1 c)
        simp only [hz, zero_mul, le_refl]
    _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]

end SingletonTransfer.Palette
