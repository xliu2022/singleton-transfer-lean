module

public import SingletonTransfer.Regularity.InjectedPartitionEnergy

/-!
# Exact finite energy transport

Cell sums prove the decomposition of an injected tagged partition into
its unchanged outside component and its actual inside partition. The
identities allow signed weights and empty domains; no positivity or
regularity assumptions are needed for these exact transport formulas.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w z t

attribute [local instance] Classical.propDecidable

section Basic

variable {X : Type u} {A : Type v} [Fintype X] [Fintype A]

/-- Group the actual conditional-mean energy by its labelled cells. -/
theorem partitionEnergy_eq_sum_cells (μ : X → ℝ) (p : X → A) (f : X → ℝ) :
    partitionEnergy μ p f = ∑ a, cellMass μ p a * cellAverage μ p f a ^ 2 := by
  simpa only [partitionEnergy, normSq, conditionalAverage, cellMass, mean,
    Function.comp_apply] using
      (mean_pushWeight p μ (fun a => cellAverage μ p f a ^ 2)).symm

omit [Fintype A] in
/-- Scaling the measure scales energy, including a zero scale. -/
theorem partitionEnergy_scale_weight (r : ℝ) (μ : X → ℝ) (p : X → A) (f : X → ℝ) :
    partitionEnergy (fun x => r * μ x) p f = r * partitionEnergy μ p f := by
  by_cases hr : r = 0
  · subst r
    simp [partitionEnergy, normSq]
  have havg (a : A) : cellAverage (fun x => r * μ x) p f a = cellAverage μ p f a := by
    unfold cellAverage cellTotal cellMass Palette.pushWeight
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hr
  simp only [partitionEnergy, normSq, conditionalAverage, havg, Finset.mul_sum, mul_assoc]

omit [Fintype A] in
/-- A constant point weight is the ambient cardinality times the same
uniform energy. Empty domains satisfy the identity as well. -/
theorem partitionEnergy_constant_weight (r : ℝ) (p : X → A) (f : X → ℝ) :
    partitionEnergy (fun _ => r) p f =
      (r * Fintype.card X) * partitionEnergy (uniformWeight X) p f := by
  have heq : (fun _ : X => r) = fun x => (r * Fintype.card X) * uniformWeight X x := by
    funext x
    have hn : (Fintype.card X : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩))
    dsimp only [uniformWeight]
    field_simp
  rw [heq, partitionEnergy_scale_weight]

end Basic

section Patch

variable {X : Type u} {Y : Type v} {A : Type w} {B : Type z}
  [Fintype X] [Fintype Y] [DecidableEq X]

/-- Restrict the old measure to the exact complement of the injected domain. -/
def outsideWeight (ι : Y ↪ X) (μ : X → ℝ) (x : X) : ℝ :=
  if ∃ y, ι y = x then 0 else μ x

theorem labelCell_patchPartition_inr (ι : Y ↪ X) (p : X → A) (q : Y → B) (b : B) :
    labelCell (patchPartition ι p q) (Sum.inr b) = (labelCell q b).image ι := by
  ext x
  by_cases hpre : ∃ y, ι y = x
  · obtain ⟨y, rfl⟩ := hpre
    simp only [mem_labelCell, patchPartition_apply, Sum.inr.injEq, Finset.mem_image,
      ι.injective.eq_iff, exists_eq_right]
  · have hnot : x ∉ (labelCell q b).image ι := by
      rintro hx
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hx
      exact hpre ⟨y, hy⟩
    simp only [mem_labelCell, patchPartition, Function.extend_apply' _ _ x hpre,
      Function.comp_apply, Sum.inl_ne_inr, hnot]

theorem labelCell_patchPartition_inl (ι : Y ↪ X) (p : X → A) (q : Y → B) (a : A) :
    labelCell (patchPartition ι p q) (Sum.inl a) =
      (labelCell p a).filter (fun x => ¬ ∃ y, ι y = x) := by
  ext x
  simp only [Finset.mem_filter, mem_labelCell]
  by_cases hpre : ∃ y, ι y = x
  · obtain ⟨y, rfl⟩ := hpre
    simp only [patchPartition_apply, Sum.inr_ne_inl, exists_apply_eq_apply,
      not_true_eq_false, and_false]
  · simp only [patchPartition, Function.extend_apply' _ _ x hpre, Function.comp_apply,
      Sum.inl.injEq, hpre, not_false_eq_true, and_true]

theorem pushWeight_patchPartition_inr (ι : Y ↪ X) (p : X → A) (q : Y → B)
    (μ : X → ℝ) (b : B) :
    Palette.pushWeight (patchPartition ι p q) μ (Sum.inr b) =
      Palette.pushWeight q (μ ∘ ι) b := by
  change (∑ x ∈ labelCell (patchPartition ι p q) (Sum.inr b), μ x) =
    ∑ y ∈ labelCell q b, μ (ι y)
  rw [labelCell_patchPartition_inr,
    Finset.sum_image (fun _ _ _ _ h => ι.injective h)]

theorem pushWeight_patchPartition_inl (ι : Y ↪ X) (p : X → A) (q : Y → B)
    (μ : X → ℝ) (a : A) :
    Palette.pushWeight (patchPartition ι p q) μ (Sum.inl a) =
      Palette.pushWeight p (outsideWeight ι μ) a := by
  change (∑ x ∈ labelCell (patchPartition ι p q) (Sum.inl a), μ x) =
    ∑ x ∈ labelCell p a, outsideWeight ι μ x
  rw [labelCell_patchPartition_inl, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ∃ y, ι y = x <;> simp only [hx, outsideWeight, ite_true,
    ite_false, not_true_eq_false, not_false_eq_true]

variable [Fintype A] [Fintype B]

/-- The outside energy is independent of the new partition. The inside
energy uses exactly the pulled-back original weights and source. -/
theorem partitionEnergy_patchPartition (ι : Y ↪ X) (p : X → A) (q : Y → B)
    (μ : X → ℝ) (f : X → ℝ) :
    partitionEnergy μ (patchPartition ι p q) f =
      partitionEnergy (outsideWeight ι μ) p f + partitionEnergy (μ ∘ ι) q (f ∘ ι) := by
  simp only [partitionEnergy_eq_sum_cells, Fintype.sum_sum_type, cellMass,
    cellAverage, cellTotal, pushWeight_patchPartition_inl, pushWeight_patchPartition_inr]
  simp only [outsideWeight, ite_mul, zero_mul, Function.comp_def]
  rfl

variable {C : Type t} [Fintype C]

omit [DecidableEq X] [Fintype A] [Fintype B] [Fintype C] in
/-- Pulling back a genuine colour indicator reads the pulled-back source. -/
theorem indicator_labelCell_comp (f : X → C) (g : Y → X) (c : C) :
    indicator (labelCell f c) ∘ g = indicator (labelCell (f ∘ g) c) := by
  funext y
  simp only [Function.comp_apply, indicator, mem_labelCell]

/-- Exact colour-energy decomposition for an actual injected patch. -/
theorem partitionColourEnergy_patchPartition (ι : Y ↪ X) (p : X → A) (q : Y → B)
    (μ : X → ℝ) (f : X → C) :
    partitionColourEnergy μ (patchPartition ι p q) f =
      partitionColourEnergy (outsideWeight ι μ) p f +
        partitionColourEnergy (μ ∘ ι) q (f ∘ ι) := by
  unfold partitionColourEnergy
  simp_rw [partitionEnergy_patchPartition, indicator_labelCell_comp]
  rw [Finset.sum_add_distrib]

omit [Fintype Y] [DecidableEq X] [Fintype A] [Fintype B] in
/-- The constant-weight identity applies to all colours simultaneously. -/
theorem partitionColourEnergy_constant_weight (r : ℝ) (p : X → A) (f : X → C) :
    partitionColourEnergy (fun _ => r) p f =
      (r * Fintype.card X) * partitionColourEnergy (uniformWeight X) p f := by
  simp only [partitionColourEnergy, partitionEnergy_constant_weight, Finset.mul_sum]

end Patch

end SingletonTransfer.Regularity
