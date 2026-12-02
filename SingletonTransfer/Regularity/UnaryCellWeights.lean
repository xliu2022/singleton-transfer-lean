module

public import SingletonTransfer.Regularity.UnaryProductRegularity
public import SingletonTransfer.Regularity.EquitableLabels
public import SingletonTransfer.Reduced.SamplingProducts

/-!
# Actual conditional vertex laws on unary cells

Conditioning uniform vertices on a nonempty partition cell gives an actual
finite probability law. Product laws are exactly uniform on the matching
product cell. Relative rectangular regularity therefore supplies absolute
probability discrepancy independently of every selected cell size.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.UnaryPartition

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {X : Type u} [Fintype X]

/-- Uniform weight on one actual unary cell, extended by zero. -/
def cellWeight (P : UnaryPartition X) (a : Fin P.size) (x : X) : ℝ :=
  if P.label x = a then ((labelCell P.label a).card : ℝ)⁻¹ else 0

theorem cellWeight_nonneg (P : UnaryPartition X) (a : Fin P.size) (x : X) :
    0 ≤ P.cellWeight a x := by
  dsimp only [cellWeight]
  split_ifs <;> positivity

theorem cellWeight_le_inv_card (P : UnaryPartition X) (a : Fin P.size) (x : X) :
    P.cellWeight a x ≤ ((labelCell P.label a).card : ℝ)⁻¹ := by
  dsimp only [cellWeight]
  split_ifs
  · exact le_rfl
  · positivity

/-- A nonempty actual cell supports an actual probability measure. -/
theorem isProbabilityWeight_cellWeight (P : UnaryPartition X) (a : Fin P.size)
    (ha : (labelCell P.label a).Nonempty) : Palette.IsProbabilityWeight (P.cellWeight a) := by
  refine ⟨P.cellWeight_nonneg a, ?_⟩
  have hcard : ((labelCell P.label a).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.card_pos.ne'
  simp only [cellWeight, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hset : (Finset.univ.filter fun x : X => P.label x = a) = labelCell P.label a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_labelCell]
  rw [hset]
  exact mul_inv_cancel₀ hcard

/-- A positive draw lies in its prescribed original cell. -/
theorem label_eq_of_cellWeight_pos (P : UnaryPartition X) (a : Fin P.size)
    {x : X} (hx : 0 < P.cellWeight a x) : P.label x = a := by
  by_contra h
  simp only [cellWeight, h, ite_false, lt_self_iff_false] at hx

/-- The actual product cell is the product of the actual unary cells. -/
theorem labelCell_profile_eq {J : Type v} [Fintype J] [DecidableEq J]
    (P : UnaryPartition X) (a : J → Fin P.size) :
    labelCell (P.profile J) a = Fintype.piFinset (fun i => labelCell P.label (a i)) := by
  ext x
  simp only [mem_labelCell, profile, Fintype.mem_piFinset, funext_iff]

theorem card_labelCell_profile {J : Type v} [Fintype J] [DecidableEq J]
    (P : UnaryPartition X) (a : J → Fin P.size) :
    (labelCell (P.profile J) a).card = ∏ i, (labelCell P.label (a i)).card := by
  rw [labelCell_profile_eq, Fintype.card_piFinset]

/-- Every nonempty unary side gives a nonempty actual product cell. -/
theorem labelCell_profile_nonempty {J : Type v} [Fintype J] [DecidableEq J]
    (P : UnaryPartition X) (a : J → Fin P.size)
    (ha : ∀ i, (labelCell P.label (a i)).Nonempty) :
    (labelCell (P.profile J) a).Nonempty := by
  apply Finset.card_pos.mp
  rw [card_labelCell_profile]
  exact Finset.prod_pos fun i _ => (ha i).card_pos

/-- The product of conditional unary laws is uniform on the actual product cell. -/
theorem pi_cellWeight {J : Type v} [Fintype J] [DecidableEq J]
    (P : UnaryPartition X) (a : J → Fin P.size) (x : J → X) :
    piWeight (fun i => P.cellWeight (a i)) x =
      if P.profile J x = a then ((labelCell (P.profile J) a).card : ℝ)⁻¹ else 0 := by
  simp only [piWeight, cellWeight, Fintype.prod_ite_zero]
  have heq : (∀ i, P.label (x i) = a i) ↔ P.profile J x = a :=
    funext_iff.symm
  simp only [heq]
  split_ifs
  · rw [card_labelCell_profile, Nat.cast_prod, Finset.prod_inv_distrib]
  · rfl

/-- Every actual relation has its relative product-cell density as
probability under the conditional coordinate laws. -/
theorem mass_pi_cellWeight {J : Type v} [Fintype J] [DecidableEq J]
    (P : UnaryPartition X) (a : J → Fin P.size) (R : Finset (J → X)) :
    mass (piWeight (fun i => P.cellWeight (a i))) R =
      relativeDensity R (labelCell (P.profile J) a) := by
  unfold mass relativeDensity
  simp only [pi_cellWeight, ← Finset.sum_filter]
  have heq : R.filter (fun x => P.profile J x = a) = R ∩ labelCell (P.profile J) a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, mem_labelCell]
  rw [heq]
  simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Product-cell masses factor exactly into the unary masses. -/
theorem cellMass_profile_eq_prod {J : Type v} [Fintype J] [DecidableEq J]
    (P : UnaryPartition X) (a : J → Fin P.size) :
    cellMass (uniformWeight (J → X)) (P.profile J) a =
      ∏ i, cellMass (uniformWeight X) P.label (a i) := by
  simp only [cellMass_uniform, card_labelCell_profile, Nat.cast_prod,
    Finset.prod_div_distrib, Fintype.card_fun, Nat.cast_pow,
    Finset.prod_const, Finset.card_univ]

/-- A relative regular product cell supplies a size-independent probability
lower bound on every rectangle, including arbitrarily small rectangles. -/
theorem regularOn_cellWeight_lower {J : Type v} [Fintype J] [DecidableEq J]
    (P : UnaryPartition X) (a : J → Fin P.size) (E : Finset (J → X))
    (ha : ∀ i, (labelCell P.label (a i)).Nonempty) {δ : ℝ} (hδ : 0 ≤ δ)
    (hreg : RegularOn E (labelCell (P.profile J) a) RectangleTest
      (relativeDensity E (labelCell (P.profile J) a)) δ)
    (Z : J → Finset X) :
    relativeDensity E (labelCell (P.profile J) a) *
        mass (piWeight (fun i => P.cellWeight (a i))) (Fintype.piFinset Z) - δ ≤
      mass (piWeight (fun i => P.cellWeight (a i))) (E ∩ Fintype.piFinset Z) := by
  let Ω := labelCell (P.profile J) a
  let W := Fintype.piFinset Z ∩ Ω
  have hWtest : RectangleTest W := by
    refine ⟨fun i => Z i ∩ labelCell P.label (a i), ?_⟩
    ext x
    simp only [Fintype.mem_piFinset, Finset.mem_inter, W, Ω,
      mem_labelCell, profile, funext_iff]
    exact forall_and
  have hWsub : W ⊆ Ω := Finset.inter_subset_right
  have hdisc := hreg.discrepancyOn
    ⟨relativeDensity_nonneg E Ω, relativeDensity_le_one E Ω⟩ hδ W hWtest hWsub
  have hlow := (abs_le.mp hdisc).1
  have hΩ : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr (P.labelCell_profile_nonempty a ha).card_pos
  rw [mass_pi_cellWeight, mass_pi_cellWeight]
  change relativeDensity E Ω * relativeDensity (Fintype.piFinset Z) Ω - δ ≤
    relativeDensity (E ∩ Fintype.piFinset Z) Ω
  unfold relativeDensity at ⊢
  apply (le_div_iff₀ hΩ).mpr
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hΩ.ne']
  change - (δ * (Ω.card : ℝ)) ≤ ((E ∩ W).card : ℝ) - relativeDensity E Ω * W.card at hlow
  have hE : (E ∩ Fintype.piFinset Z) ∩ Ω = E ∩ W := Finset.inter_assoc _ _ _
  rw [hE]
  change relativeDensity E Ω * (W.card : ℝ) - δ * Ω.card ≤ (E ∩ W).card
  linarith only [hlow]

end SingletonTransfer.Regularity.UnaryPartition
