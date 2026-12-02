module

public import SingletonTransfer.Palette.RainbowDegreeSampling

/-!
# Influence of one sampled palette color

Changing one sampled color affects only ordered pairs containing its
position. There are at most `2m` such pairs, so every fixed-color
normalized coordinate degree has influence at most `2/m`.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {m : ℕ} {V : Type u}

attribute [local instance] Classical.propDecidable

theorem sampledSectionValue_bounded_difference (P : Palette 3 V)
    (s : Fin 3) (j i : Fin m) (c a : V) (σ : Fin m → V) :
    |sampledSectionValue P s j c σ -
      sampledSectionValue P s j c (Function.update σ i a)| ≤ 2 / (m : ℝ) := by
  let f (ψ : Fin m → V) (p : Fin m × Fin m) : ℝ :=
    if Fin.insertNth s c ![ψ p.1, ψ p.2] ∈ P.tuples then 1 else 0
  let cost (p : Fin m × Fin m) : ℝ :=
    (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)
  have hpoint (p : Fin m × Fin m) :
      |f σ p - f (Function.update σ i a) p| ≤ cost p := by
    dsimp only [f, cost]
    by_cases h1 : p.1 = i
    · simp only [h1, ↓reduceIte]
      split_ifs <;> norm_num
    · by_cases h2 : p.2 = i
      · simp only [h2, h1, ↓reduceIte]
        split_ifs <;> norm_num
      · simp only [Function.update_of_ne h1, Function.update_of_ne h2,
          h1, h2, ↓reduceIte, sub_self, abs_zero, add_zero, le_refl]
  have hsum :
      |(∑ p ∈ otherPositionPairs j, f σ p) -
        ∑ p ∈ otherPositionPairs j, f (Function.update σ i a) p| ≤ 2 * (m : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ p ∈ otherPositionPairs j, |f σ p - f (Function.update σ i a) p| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ otherPositionPairs j, cost p := Finset.sum_le_sum (fun p _ => hpoint p)
      _ ≤ ∑ p : Fin m × Fin m, cost p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun p _ _ => by dsimp only [cost]; split_ifs <;> norm_num)
      _ = _ := by
        have hfirst : (∑ p : Fin m × Fin m, if p.1 = i then (1 : ℝ) else 0) = m := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp
        have hsecond : (∑ p : Fin m × Fin m, if p.2 = i then (1 : ℝ) else 0) = m := by
          rw [Fintype.sum_prod_type]
          simp
        simp only [cost, Finset.sum_add_distrib, hfirst, hsecond]
        ring
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne' 
  change |(∑ p ∈ otherPositionPairs j, f σ p) / (m : ℝ) ^ 2 -
    (∑ p ∈ otherPositionPairs j, f (Function.update σ i a) p) / (m : ℝ) ^ 2| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg (m : ℝ))]
  calc
    _ ≤ (2 * (m : ℝ)) / (m : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hsum (sq_nonneg _)
    _ = _ := by field_simp

end SingletonTransfer.Palette
