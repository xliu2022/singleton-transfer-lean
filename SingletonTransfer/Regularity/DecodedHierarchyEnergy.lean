module

public import SingletonTransfer.Regularity.ApproximateRefinementEnergy

/-!
# Energy retained by compatible approximate hierarchy decoding

The old hierarchy need not be exactly refined. The same explicit local
profile decoders used by the actual hierarchy construction determine the
global decoder. Their measured face-label errors pay for all lost energy.
Source-relation changes can then be charged separately on the same new
hierarchy, using actual assignment counts throughout.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators symmDiff
open WeightedKernel Reduced.Sampling PartiteComplex

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {s : ℕ} {a b : ℕ → ℕ}

/-- Compatible face decoders retain energy up to twice their summed actual
face-label error budgets. No exact hierarchy refinement is assumed. -/
theorem partitionEnergy_decoded_hierarchy_le
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s),
      Profile Y.val s b → Fin (a Y.val.card))
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (herror : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val))
    (f : (∀ i, V i) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    partitionEnergy (uniformWeight (∀ i, V i)) (ofAssignment P) f ≤
      partitionEnergy (uniformWeight (∀ i, V i)) (ofAssignment Q) f + 2 * ∑ Y, η Y := by
  have h := partitionEnergy_uniform_le_of_approximate_refinement hf
    (ofAssignment P) (ofAssignment Q) (decodeProfile decode)
  have hedit := decodedProfile_edit_bound P Q decode η herror
  have hcard : (0 : ℝ) < Fintype.card (∀ i, V i) := Nat.cast_pos.mpr Fintype.card_pos
  have hfrac : (((changedLabels (ofAssignment P)
      (decodeProfile decode ∘ ofAssignment Q)).card : ℝ) / Fintype.card (∀ i, V i)) ≤
      ∑ Y, η Y := (div_le_iff₀ hcard).mpr hedit
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 2)))

/-- The same bound applies to an actual edge relation on the assignment
space. Empty old or new profile cells do not need special treatment. -/
theorem partitionEnergy_indicator_decoded_hierarchy_le
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s),
      Profile Y.val s b → Fin (a Y.val.card))
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (herror : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val))
    (E : Finset (∀ i, V i)) :
    partitionEnergy (uniformWeight (∀ i, V i)) (ofAssignment P) (indicator E) ≤
      partitionEnergy (uniformWeight (∀ i, V i)) (ofAssignment Q) (indicator E) +
        2 * ∑ Y, η Y := by
  apply partitionEnergy_decoded_hierarchy_le P Q decode η herror (indicator E)
  intro x
  unfold indicator
  split_ifs <;> norm_num

/-- Hierarchy decoding errors and source-relation edits have separate
explicit charges on the same actual new hierarchy. -/
theorem partitionEnergy_decoded_hierarchy_source_edit_le
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s),
      Profile Y.val s b → Fin (a Y.val.card))
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (herror : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val))
    (E F : Finset (∀ i, V i)) :
    partitionEnergy (uniformWeight (∀ i, V i)) (ofAssignment P) (indicator E) ≤
      partitionEnergy (uniformWeight (∀ i, V i)) (ofAssignment Q) (indicator F) +
        2 * ∑ Y, η Y + 2 * (((E ∆ F).card : ℝ) / Fintype.card (∀ i, V i)) := by
  have hh := partitionEnergy_indicator_decoded_hierarchy_le P Q decode η herror E
  have hs := (abs_le.mp
    (abs_partitionEnergy_uniform_indicator_sub_le (ofAssignment Q) E F)).2
  linarith

/-- A finite relation family retains its summed energy with a common actual
hierarchy decoder. The decoder cost is paid once for each source relation. -/
theorem sum_partitionEnergy_decoded_hierarchy_source_edit_le
    {J : Type w} [Fintype J]
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s),
      Profile Y.val s b → Fin (a Y.val.card))
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (herror : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val))
    (E F : J → Finset (∀ i, V i)) :
    (∑ j, partitionEnergy (uniformWeight (∀ i, V i)) (ofAssignment P) (indicator (E j))) ≤
      (∑ j, partitionEnergy (uniformWeight (∀ i, V i)) (ofAssignment Q) (indicator (F j))) +
        2 * Fintype.card J * (∑ Y, η Y) +
          2 * ∑ j, (((E j ∆ F j).card : ℝ) / Fintype.card (∀ i, V i)) := by
  calc
    _ ≤ ∑ j, (partitionEnergy (uniformWeight (∀ i, V i)) (ofAssignment Q)
        (indicator (F j)) + 2 * ∑ Y, η Y +
          2 * (((E j ∆ F j).card : ℝ) / Fintype.card (∀ i, V i))) :=
      Finset.sum_le_sum (fun j _ =>
        partitionEnergy_decoded_hierarchy_source_edit_le P Q decode η herror (E j) (F j))
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring

/-- For an actual colouring, the source-change charge is four times the
actual changed-point fraction, independent of its number of colours. The
common hierarchy-decoding cost retains its explicit colour-count factor. -/
theorem sum_partitionEnergy_decoded_hierarchy_colour_edit_le
    {J : Type w} [Fintype J]
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s),
      Profile Y.val s b → Fin (a Y.val.card))
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (herror : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val))
    (f g : (∀ i, V i) → J) :
    (∑ j, partitionEnergy (uniformWeight (∀ i, V i)) (ofAssignment P)
      (indicator (labelCell f j))) ≤
      (∑ j, partitionEnergy (uniformWeight (∀ i, V i)) (ofAssignment Q)
        (indicator (labelCell g j))) +
          2 * Fintype.card J * (∑ Y, η Y) +
            4 * (((changedLabels f g).card : ℝ) / Fintype.card (∀ i, V i)) := by
  have h := sum_partitionEnergy_decoded_hierarchy_source_edit_le P Q decode η herror
    (fun j => labelCell f j) (fun j => labelCell g j)
  have hsum : (∑ j : J, ((labelCell f j ∆ labelCell g j).card : ℝ)) =
      2 * (changedLabels f g).card := by
    have hc := sum_labelCell_symmDiff_card f g Finset.univ
    simp only [Finset.inter_univ] at hc
    exact_mod_cast hc
  rw [← Finset.sum_div, hsum] at h
  convert h using 1; ring

end SingletonTransfer.Regularity.ComplexPartition
