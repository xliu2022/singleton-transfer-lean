module

public import SingletonTransfer.Regularity.RefinementEnergy
public import SingletonTransfer.Regularity.LabelEditBounds

/-!
# Energy stability under actual changes of the source

The partition is fixed while the source function or colouring changes.
Polarization bounds the energy change by twice the weighted `L¹` change.
For actual finite colourings the resulting bound uses actual changed-point
counts, has no cell-volume hypothesis, and includes unused partition labels.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators symmDiff
open WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} [Fintype X] [Fintype A]

/-- The exact polarization identity leaves the source change unaveraged. -/
theorem partitionEnergy_sub_eq_source_pairing {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (f g : X → ℝ) :
    partitionEnergy μ p f - partitionEnergy μ p g =
      inner μ (fun x => f x - g x)
        (fun x => conditionalAverage μ p f x + conditionalAverage μ p g x) := by
  have hf := conditionalAverage_pairing hμ p f
    (fun a => cellAverage μ p f a + cellAverage μ p g a)
  have hg := conditionalAverage_pairing hμ p g
    (fun a => cellAverage μ p f a + cellAverage μ p g a)
  change inner μ (conditionalAverage μ p f)
      (fun x => conditionalAverage μ p f x + conditionalAverage μ p g x) = _ at hf
  change inner μ (conditionalAverage μ p g)
      (fun x => conditionalAverage μ p f x + conditionalAverage μ p g x) = _ at hg
  calc
    _ = inner μ (conditionalAverage μ p f)
          (fun x => conditionalAverage μ p f x + conditionalAverage μ p g x) -
        inner μ (conditionalAverage μ p g)
          (fun x => conditionalAverage μ p f x + conditionalAverage μ p g x) := by
      simp only [partitionEnergy, normSq, WeightedKernel.inner, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [hf, hg]
      simp only [WeightedKernel.inner, Function.comp_apply, conditionalAverage,
        mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- Conditional-mean energy is `2`-Lipschitz in weighted `L¹` on `[0,1]`.
The weights need only be nonnegative; normalization is not required. -/
theorem abs_partitionEnergy_sub_le_mean_abs {μ f g : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    |partitionEnergy μ p f - partitionEnergy μ p g| ≤
      2 * mean μ (fun x => |f x - g x|) := by
  rw [partitionEnergy_sub_eq_source_pairing hμ]
  calc
    _ ≤ ∑ x, |μ x * (f x - g x) *
        (conditionalAverage μ p f x + conditionalAverage μ p g x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, 2 * (μ x * |f x - g x|) := by
      apply Finset.sum_le_sum
      intro x _
      have hfx := conditionalAverage_mem_Icc hμ hf p x
      have hgx := conditionalAverage_mem_Icc hμ hg p x
      rw [abs_mul, abs_mul, abs_of_nonneg (hμ x),
        abs_of_nonneg (add_nonneg hfx.1 hgx.1)]
      have hle : conditionalAverage μ p f x + conditionalAverage μ p g x ≤ 2 := by
        linarith [hfx.2, hgx.2]
      calc
        _ ≤ (μ x * |f x - g x|) * 2 := mul_le_mul_of_nonneg_left hle
          (mul_nonneg (hμ x) (abs_nonneg (f x - g x)))
        _ = _ := by ring
    _ = _ := by rw [← Finset.mul_sum]; rfl

/-- The indicator version is paid for by the actual symmetric-difference mass. -/
theorem abs_partitionEnergy_indicator_sub_le_mass [DecidableEq X]
    {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (E F : Finset X) :
    |partitionEnergy μ p (indicator E) - partitionEnergy μ p (indicator F)| ≤
      2 * mass μ (E ∆ F) := by
  have hind (x : X) : |indicator E x - indicator F x| = indicator (E ∆ F) x := by
    by_cases he : x ∈ E <;> by_cases hf : x ∈ F <;>
      simp [indicator, Finset.mem_symmDiff, he, hf]
  have hI (S : Finset X) (x : X) : indicator S x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold indicator
    split_ifs <;> norm_num
  have h := abs_partitionEnergy_sub_le_mean_abs hμ p (hI E) (hI F)
  simpa only [hind, mean_indicator] using h

/-- Actual finite symmetric-difference counts control uniform partition energy,
including an empty underlying type. -/
theorem abs_partitionEnergy_uniform_indicator_sub_le [DecidableEq X]
    (p : X → A) (E F : Finset X) :
    |partitionEnergy (uniformWeight X) p (indicator E) -
      partitionEnergy (uniformWeight X) p (indicator F)| ≤
      2 * (((E ∆ F).card : ℝ) / Fintype.card X) := by
  have h := abs_partitionEnergy_indicator_sub_le_mass (μ := uniformWeight X)
    (fun x : X => by dsimp [uniformWeight]; positivity) p E F
  simpa only [mass_uniform] using h

/-- One colour costs at most twice the changed-point fraction, independent of
the numbers and sizes of the partition cells. -/
theorem abs_partitionEnergy_colour_sub_le [DecidableEq X] {C : Type w}
    (p : X → A) (f g : X → C) (j : C) :
    |partitionEnergy (uniformWeight X) p (indicator (labelCell f j)) -
      partitionEnergy (uniformWeight X) p (indicator (labelCell g j))| ≤
      2 * (((changedLabels f g).card : ℝ) / Fintype.card X) := by
  refine (abs_partitionEnergy_uniform_indicator_sub_le p _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (labelCell_symmDiff_subset_changedLabels f g j)

/-- Summing over all colours costs only four times the actual edited fraction;
each changed point belongs to exactly two colour symmetric differences. -/
theorem sum_abs_partitionEnergy_colour_sub_le [DecidableEq X] {C : Type w}
    [Fintype C] (p : X → A) (f g : X → C) :
    (∑ j, |partitionEnergy (uniformWeight X) p (indicator (labelCell f j)) -
      partitionEnergy (uniformWeight X) p (indicator (labelCell g j))|) ≤
      4 * (((changedLabels f g).card : ℝ) / Fintype.card X) := by
  have hsum : (∑ j : C, ((labelCell f j ∆ labelCell g j).card : ℝ)) =
      2 * (changedLabels f g).card := by
    have h := sum_labelCell_symmDiff_card f g Finset.univ
    simp only [Finset.inter_univ] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ j : C, 2 * (((labelCell f j ∆ labelCell g j).card : ℝ) /
        Fintype.card X) := Finset.sum_le_sum
      (fun j _ => abs_partitionEnergy_uniform_indicator_sub_le p _ _)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_div, hsum]; ring

/-- A raw coarse/fine gap remains controlled after changing the source.
Refinement is unnecessary for this stability estimate itself. -/
theorem partitionEnergy_gap_source_edit_le [DecidableEq X]
    {B : Type w} [Fintype B] (p : X → A) (q : X → B) (E F : Finset X) :
    partitionEnergy (uniformWeight X) q (indicator F) -
        partitionEnergy (uniformWeight X) p (indicator F) ≤
      partitionEnergy (uniformWeight X) q (indicator E) -
        partitionEnergy (uniformWeight X) p (indicator E) +
          4 * (((E ∆ F).card : ℝ) / Fintype.card X) := by
  have hp := abs_partitionEnergy_uniform_indicator_sub_le p E F
  have hq := abs_partitionEnergy_uniform_indicator_sub_le q E F
  have hp' := (abs_le.mp hp).2
  have hq' := (abs_le.mp hq).1
  linarith

end SingletonTransfer.Regularity
