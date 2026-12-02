module

public import SingletonTransfer.Regularity.HierarchyDecoding
public import SingletonTransfer.Regularity.ComplexEditRegularity

/-!
# Actual boundary errors across different label alphabets

Small errors in the local decoders compare the old hierarchy with the
decoded hierarchy. The fine new hierarchy is contained in its decoded
one, so these comparisons give one-sided leakage bounds for its cells
and boundaries. They do not compare the volumes of fine and coarse cells.

-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators symmDiff
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] {s : ℕ} {a b : ℕ → ℕ}

/-- Decode errors on all selected subfaces control the actual cell difference.
Each edit is normalized by the number of assignments on its own face. -/
theorem relation_decode_symmDiff_bound
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s), Profile Y.val s b → Fin (a Y.val.card))
    (p : Profile I s a) (X : Finset I)
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (herror : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val)) :
    ((relation P p X ∆ relation (Q.decode decode) p X).card : ℝ) ≤
      (∑ Y ∈ (Finset.univ.filter fun Y : ↥(completeFaces (I := I) s) => Y.val ⊆ X),
        η Y) * Fintype.card (LocalVertices V X) :=
  relation_edit_bound P (Q.decode decode) p X η herror

/-- Only selected proper-subface errors affect the actual lower boundary. -/
theorem lowerDomain_decode_symmDiff_bound
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s), Profile Y.val s b → Fin (a Y.val.card))
    (p : Profile I s a) (X : Finset I)
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (herror : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val)) :
    ((lowerDomain (relation P p) X ∆
      lowerDomain (relation (Q.decode decode) p) X).card : ℝ) ≤
        lowerLabelEditSum η X * Fintype.card (LocalVertices V X) :=
  lowerDomain_relation_edit_bound P (Q.decode decode) p X η herror

/-- The part of a fine new cell outside its decoded old cell is small.
There is no conclusion that the fine and old cell volumes are close. -/
theorem relation_decode_leakage_bound
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s), Profile Y.val s b → Fin (a Y.val.card))
    (p : Profile I s b) (X : Finset I)
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (herror : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val)) :
    ((relation Q p X \ relation P (decodeProfile decode p) X).card : ℝ) ≤
      (∑ Y ∈ (Finset.univ.filter fun Y : ↥(completeFaces (I := I) s) => Y.val ⊆ X),
        η Y) * Fintype.card (LocalVertices V X) := by
  have hsub : relation Q p X \ relation P (decodeProfile decode p) X ⊆
      relation P (decodeProfile decode p) X ∆
        relation (Q.decode decode) (decodeProfile decode p) X := by
    intro x hx
    obtain ⟨hnew, hold⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_symmDiff.mpr (Or.inr
      ⟨relation_subset_decoded Q decode p X hnew, hold⟩)
  refine le_trans ?_
    (relation_decode_symmDiff_bound P Q decode (decodeProfile decode p) X η herror)
  exact_mod_cast Finset.card_le_card hsub

/-- The fine boundary can lose arbitrary old volume; only its leakage out
of the decoded old boundary is bounded by the proper-subface edit budget. -/
theorem lowerDomain_decode_leakage_bound
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s), Profile Y.val s b → Fin (a Y.val.card))
    (p : Profile I s b) (X : Finset I)
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (herror : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val)) :
    ((lowerDomain (relation Q p) X \
      lowerDomain (relation P (decodeProfile decode p)) X).card : ℝ) ≤
        lowerLabelEditSum η X * Fintype.card (LocalVertices V X) := by
  have hsub : lowerDomain (relation Q p) X \
      lowerDomain (relation P (decodeProfile decode p)) X ⊆
      lowerDomain (relation P (decodeProfile decode p)) X ∆
        lowerDomain (relation (Q.decode decode) (decodeProfile decode p)) X := by
    intro x hx
    obtain ⟨hnew, hold⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_symmDiff.mpr (Or.inr
      ⟨lowerDomain_subset_decoded Q decode p X hnew, hold⟩)
  refine le_trans ?_
    (lowerDomain_decode_symmDiff_bound P Q decode (decodeProfile decode p) X η herror)
  exact_mod_cast Finset.card_le_card hsub

/-- An old boundary-volume lower bound transfers to the decoded coarse
boundary, after subtracting the proper-subface error. -/
theorem lowerDomain_decode_volume_bound
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s), Profile Y.val s b → Fin (a Y.val.card))
    (p : Profile I s a) (X : Finset I)
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (herror : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val))
    {ρ : ℝ} (hvolume : ρ * (Fintype.card (LocalVertices V X) : ℝ) ≤
      (lowerDomain (relation P p) X).card) :
    (ρ - lowerLabelEditSum η X) * (Fintype.card (LocalVertices V X) : ℝ) ≤
      (lowerDomain (relation (Q.decode decode) p) X).card :=
  lowerDomain_volume_after_label_edits P (Q.decode decode) p X η herror hvolume

end SingletonTransfer.Regularity.ComplexPartition
