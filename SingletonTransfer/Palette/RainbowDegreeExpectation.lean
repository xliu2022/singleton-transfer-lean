module

public import SingletonTransfer.Palette.RainbowDegreeSampling
public import SingletonTransfer.Palette.CoordinateDegreeWeights
public import SingletonTransfer.Weighted.Sections

/-!
# Means of sampled rainbow coordinate degrees

The mean fixed-color degree is the original degree times the exact fraction
of ordered pairs that avoid the prescribed position and each other.
The resulting loss is at most `3/m`, independently of the original palette.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {m : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

theorem mean_sampled_pair_section (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (s : Fin 3) (c : V) {a b : Fin m} (hab : a ≠ b) :
    mean (piWeight (fun _ : Fin m => w)) (fun σ =>
      if Fin.insertNth s c ![σ a, σ b] ∈ P.tuples then 1 else 0) =
        conditionalDegree P w s c := by
  classical
  have h := sum_injective_restriction_weight hw ![a, b]
    ((injective_pair_iff a b).mpr hab)
    (fun t : Fin 2 → V => if Fin.insertNth s c t ∈ P.tuples then 1 else 0)
  have hcomp (σ : Fin m → V) : σ ∘ ![a, b] = ![σ a, σ b] := by
    funext i
    fin_cases i <;> rfl
  rw [conditionalDegree_eq_section]
  simpa only [mean, piWeight, hcomp, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero] using h

theorem mean_sampledSectionValue (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (s : Fin 3) (j : Fin m) (c : V) :
    mean (piWeight (fun _ : Fin m => w)) (sampledSectionValue P s j c) =
      (((m - 1) * (m - 2) : ℕ) : ℝ) / (m : ℝ) ^ 2 * conditionalDegree P w s c := by
  classical
  unfold sampledSectionValue
  simp only [mean, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (p : Fin m × Fin m) (hp : p ∈ otherPositionPairs j) :
      (∑ σ : Fin m → V, piWeight (fun _ : Fin m => w) σ *
        if Fin.insertNth s c ![σ p.1, σ p.2] ∈ P.tuples then 1 else 0) =
          conditionalDegree P w s c :=
    mean_sampled_pair_section P hw s c ((mem_otherPositionPairs j p.1 p.2).mp hp).2.2
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_const, nsmul_eq_mul, card_otherPositionPairs]
  ring

private theorem sampled_pair_ratio_bounds (hm : 2 ≤ m) :
    0 ≤ (((m - 1) * (m - 2) : ℕ) : ℝ) / (m : ℝ) ^ 2 ∧
    (((m - 1) * (m - 2) : ℕ) : ℝ) / (m : ℝ) ^ 2 ≤ 1 ∧
    1 - (((m - 1) * (m - 2) : ℕ) : ℝ) / (m : ℝ) ^ 2 ≤ 3 / (m : ℝ) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hcast : (((m - 1) * (m - 2) : ℕ) : ℝ) = ((m : ℝ) - 1) * (m - 2) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hm]
    norm_num
  rw [hcast]
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _), ?_, ?_⟩
  · apply (div_le_one (sq_pos_of_pos hmR)).mpr
    nlinarith
  · apply (le_div_iff₀ hmR).mpr
    have he : (1 - ((m : ℝ) - 1) * (m - 2) / (m : ℝ) ^ 2) * m = 3 - 2 / m := by
      field_simp
      ring
    rw [he]
    exact sub_le_self _ (div_nonneg (by norm_num) hmR.le)

theorem mean_sampledSectionValue_lower (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hm : 2 ≤ m) {d : ℝ}
    (hd : P.CoordinateDegreeAtLeast w d) (s : Fin 3) (j : Fin m) {c : V}
    (hc : 0 < w c) :
    d - 3 / (m : ℝ) ≤
      mean (piWeight (fun _ : Fin m => w)) (sampledSectionValue P s j c) := by
  rw [mean_sampledSectionValue P hw]
  let r : ℝ := (((m - 1) * (m - 2) : ℕ) : ℝ) / (m : ℝ) ^ 2
  have hr := sampled_pair_ratio_bounds hm
  change 0 ≤ r ∧ r ≤ 1 ∧ 1 - r ≤ 3 / (m : ℝ) at hr
  have hD0 := conditionalDegree_nonneg P hw.1 s c
  have hD1 := conditionalDegree_le_one_of_probabilityWeight P hw s c
  have hmul := mul_le_mul_of_nonneg_left hD1 (sub_nonneg.mpr hr.2.1)
  have hdc := hd s c hc
  dsimp only [r] at hmul
  nlinarith only [hmul, hdc, hr.2.2]

end SingletonTransfer.Palette
