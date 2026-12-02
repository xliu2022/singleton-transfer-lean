module

public import SingletonTransfer.Regularity.ApproximateRefinementEnergy
public import SingletonTransfer.Weighted.SetSections

/-!
# A colour potential on one fixed weighted finite domain

The weights need not be a probability distribution. In particular they may
be supported on actual rank-k vertex sets, with weight k! / N^k. Both
decoding and source losses are measured in this same fixed measure.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators symmDiff
open WeightedKernel

universe u v w z

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} {B : Type w} {C : Type z}
  [Fintype X] [Fintype A] [Fintype B] [Fintype C] [weightedColourDecEqX : DecidableEq X]

/-- One fixed-domain potential for an actual finite source colouring. -/
def partitionColourEnergy (μ : X → ℝ) (p : X → A) (f : X → C) : ℝ :=
  ∑ c, partitionEnergy μ p (indicator (labelCell f c))

omit [Fintype A] [Fintype B] in
/-- Each actual recolouring is counted in exactly two colour differences,
also for nonuniform weights and weights supported on a proper subset. -/
theorem sum_mass_colour_symmDiff (μ : X → ℝ) (f g : X → C) :
    (∑ c, mass μ (labelCell f c ∆ labelCell g c)) = 2 * mass μ (changedLabels f g) := by
  have hpoint (x : X) : (∑ c, indicator (labelCell f c ∆ labelCell g c) x) =
      2 * indicator (changedLabels f g) x := by
    have h : (∑ c, (((labelCell f c ∆ labelCell g c) ∩ {x}).card : ℝ)) =
        2 * ((changedLabels f g ∩ {x}).card : ℝ) := by
      exact_mod_cast sum_labelCell_symmDiff_card f g {x}
    have hdec : weightedColourDecEqX = Classical.decEq X := Subsingleton.elim _ _
    rw [hdec] at h ⊢
    let weightedPointDecEqX : DecidableEq X := Classical.decEq X
    simpa only [Finset.inter_singleton, apply_ite, Finset.card_singleton,
      Finset.card_empty, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, indicator] using h
  simp_rw [← mean_indicator]
  unfold mean
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hpoint]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

omit [Fintype B] in
/-- Source edits cost four times their actual fixed-domain mass, with
no multiplier for the number of colours. -/
theorem abs_partitionColourEnergy_source_sub_le {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (f g : X → C) :
    |partitionColourEnergy μ p f - partitionColourEnergy μ p g| ≤
      4 * mass μ (changedLabels f g) := by
  unfold partitionColourEnergy
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c, |partitionEnergy μ p (indicator (labelCell f c)) -
        partitionEnergy μ p (indicator (labelCell g c))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, 2 * mass μ (labelCell f c ∆ labelCell g c) :=
      Finset.sum_le_sum (fun c _ => abs_partitionEnergy_indicator_sub_le_mass hμ p _ _)
    _ = _ := by rw [← Finset.mul_sum, sum_mass_colour_symmDiff]; ring

omit [Fintype A] [Fintype B] [DecidableEq X] in
theorem partitionColourEnergy_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (p : X → A) (f : X → C) : 0 ≤ partitionColourEnergy μ p f :=
  Finset.sum_nonneg (fun _ _ => partitionEnergy_nonneg hμ _ _)

omit [Fintype A] [Fintype B] in
/-- The capacity is independent of the partition alphabet and every later
vertex refinement; only the fixed source colours and total weight enter. -/
theorem partitionColourEnergy_le_card_mul_mass {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (f : X → C) :
    partitionColourEnergy μ p f ≤ Fintype.card C * mass μ Finset.univ := by
  have hind (c : C) (x : X) : indicator (labelCell f c) x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold indicator
    split_ifs <;> norm_num
  have henergy (c : C) : partitionEnergy μ p (indicator (labelCell f c)) ≤
      mass μ Finset.univ := by
    apply Finset.sum_le_sum
    intro x _
    have hx := conditionalAverage_mem_Icc hμ (hind c) p x
    exact mul_le_of_le_one_right (hμ x) (by nlinarith [hx.1, hx.2])
  calc
    _ ≤ ∑ _c : C, mass μ Finset.univ := Finset.sum_le_sum (fun c _ => henergy c)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Actual partition decoding errors and actual source changes give a
fixed-domain energy comparison; no energy inequality is assumed. -/
theorem partitionColourEnergy_le_of_decoder_source_edit {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (q : X → B) (decode : B → A)
    (f g : X → C) :
    partitionColourEnergy μ p f ≤ partitionColourEnergy μ q g +
      2 * Fintype.card C * mass μ (changedLabels p (decode ∘ q)) +
      4 * mass μ (changedLabels f g) := by
  have hdecode : partitionColourEnergy μ p f ≤ partitionColourEnergy μ q f +
      2 * Fintype.card C * mass μ (changedLabels p (decode ∘ q)) := by
    have hind (c : C) (x : X) : indicator (labelCell f c) x ∈ Set.Icc (0 : ℝ) 1 := by
      unfold indicator
      split_ifs <;> norm_num
    calc
      _ ≤ ∑ c, (partitionEnergy μ q (indicator (labelCell f c)) +
          2 * mass μ (changedLabels p (decode ∘ q))) :=
        Finset.sum_le_sum (fun c _ => partitionEnergy_le_of_approximate_refinement
          hμ (hind c) p q decode)
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, partitionColourEnergy]
        ring
  have hsource := (abs_le.mp (abs_partitionColourEnergy_source_sub_le hμ q f g)).2
  linarith only [hdecode, hsource]

end SingletonTransfer.Regularity
