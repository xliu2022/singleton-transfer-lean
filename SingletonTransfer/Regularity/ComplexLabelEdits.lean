module

public import SingletonTransfer.Regularity.AssignmentCylinderCounts
public import SingletonTransfer.Regularity.ComplexProfiles
public import SingletonTransfer.Regularity.LabelEditBounds

/-!
# Propagating actual multilayer label changes

Two multilayer labelings induce different complete profiles precisely when
one of their actual face labels changes. Each change lifts to a cylinder,
so its local relative size is unchanged in a larger assignment space.
These exact counts control individual profile fibers, coherent relations,
and the lower domains on which higher-rank regularity is measured.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators symmDiff
open PartiteComplex LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  {s : ℕ} {a : ℕ → ℕ} [∀ i, Fintype (V i)]

/-- A global profile changes exactly on the union of the actual face-edit cylinders. -/
theorem changedProfiles_eq_biUnion (P Q : Labeling V s a) :
    changedLabels (ofAssignment P) (ofAssignment Q) =
      Finset.univ.biUnion (fun Y : ↥(completeFaces (I := I) s) =>
        globalCylinder Y.val (changedLabels (P.label Y) (Q.label Y))) := by
  classical
  ext x
  simp only [mem_changedLabels, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_globalCylinder, ne_eq, funext_iff, ofAssignment_apply, not_forall]

theorem card_changedProfiles_le (P Q : Labeling V s a) :
    (changedLabels (ofAssignment P) (ofAssignment Q)).card ≤
      ∑ Y : ↥(completeFaces (I := I) s),
        (changedLabels (P.label Y) (Q.label Y)).card *
          Fintype.card (LocalVertices V (Finset.univ \ Y.val)) := by
  classical
  rw [changedProfiles_eq_biUnion]
  exact Finset.card_biUnion_le.trans_eq (by simp only [card_globalCylinder])

/-- Face edit proportions add, with no additional factor for the number of labels. -/
theorem changedProfiles_edit_bound (P Q : Labeling V s a)
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (hedit : ∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
      η Y * Fintype.card (LocalVertices V Y.val)) :
    ((changedLabels (ofAssignment P) (ofAssignment Q)).card : ℝ) ≤
      (∑ Y : ↥(completeFaces (I := I) s), η Y) * Fintype.card (∀ i, V i) := by
  classical
  rw [changedProfiles_eq_biUnion]
  have hunion :
      ((Finset.univ.biUnion (fun Y : ↥(completeFaces (I := I) s) =>
        globalCylinder Y.val (changedLabels (P.label Y) (Q.label Y)))).card : ℝ) ≤
      ∑ Y : ↥(completeFaces (I := I) s),
        ((globalCylinder Y.val (changedLabels (P.label Y) (Q.label Y))).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ)
      (t := fun Y : ↥(completeFaces (I := I) s) =>
        globalCylinder Y.val (changedLabels (P.label Y) (Q.label Y))))
  refine hunion.trans ?_
  calc
    _ ≤ ∑ Y : ↥(completeFaces (I := I) s), η Y * Fintype.card (∀ i, V i) :=
      Finset.sum_le_sum fun Y _ => globalCylinder_edit_bound Y.val _ (hedit Y)
    _ = _ := (Finset.sum_mul ..).symm

theorem fiber_symmDiff_subset_changedProfiles (P Q : Labeling V s a)
    (p : Profile I s a) :
    fiber P p ∆ fiber Q p ⊆ changedLabels (ofAssignment P) (ofAssignment Q) := by
  classical
  intro x hx
  rw [mem_changedLabels]
  intro hsame
  rcases Finset.mem_symmDiff.mp hx with hx | hx
  · apply hx.2
    rw [mem_fiber, ← hsame]
    exact (mem_fiber P p x).mp hx.1
  · apply hx.2
    rw [mem_fiber, hsame]
    exact (mem_fiber Q p x).mp hx.1

theorem fiber_symmDiff_card_le (P Q : Labeling V s a) (p : Profile I s a) :
    (fiber P p ∆ fiber Q p).card ≤
      ∑ Y : ↥(completeFaces (I := I) s),
        (changedLabels (P.label Y) (Q.label Y)).card *
          Fintype.card (LocalVertices V (Finset.univ \ Y.val)) :=
  (Finset.card_le_card (fiber_symmDiff_subset_changedProfiles P Q p)).trans
    (card_changedProfiles_le P Q)

theorem fiber_edit_bound (P Q : Labeling V s a) (p : Profile I s a)
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (hedit : ∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
      η Y * Fintype.card (LocalVertices V Y.val)) :
    ((fiber P p ∆ fiber Q p).card : ℝ) ≤
      (∑ Y : ↥(completeFaces (I := I) s), η Y) * Fintype.card (∀ i, V i) := by
  refine le_trans ?_ (changedProfiles_edit_bound P Q η hedit)
  exact_mod_cast Finset.card_le_card (fiber_symmDiff_subset_changedProfiles P Q p)

/-- Summed over all profiles, each changed assignment occurs exactly twice. -/
theorem sum_fiber_symmDiff_card (P Q : Labeling V s a) :
    ∑ p : Profile I s a, (fiber P p ∆ fiber Q p).card =
      2 * (changedLabels (ofAssignment P) (ofAssignment Q)).card := by
  classical
  have hcell (R : Labeling V s a) (p : Profile I s a) :
      fiber R p = labelCell (ofAssignment R) p := by
    ext x
    simp only [mem_fiber, mem_labelCell]
  simp_rw [hcell]
  simpa only [Finset.inter_univ] using
    sum_labelCell_symmDiff_card (ofAssignment P) (ofAssignment Q) Finset.univ

/-- A changed coherent relation witnesses a changed selected label on that face. -/
theorem relation_symmDiff_subset_biUnion (P Q : Labeling V s a)
    (p : Profile I s a) (X : Finset I) :
    relation P p X ∆ relation Q p X ⊆
      (Finset.univ.filter (fun Y : ↥(completeFaces (I := I) s) => Y.val ⊆ X)).biUnion
        (fun Y => localCylinder X Y.val (changedLabels (P.label Y) (Q.label Y))) := by
  classical
  intro x hx
  by_contra hnot
  have hsame (Y : ↥(completeFaces (I := I) s)) (hYX : Y.val ⊆ X) :
      P.label Y (restrict hYX x) = Q.label Y (restrict hYX x) := by
    by_contra hlabel
    apply hnot
    refine Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYX⟩, ?_⟩
    rw [mem_localCylinder_of_subset hYX, mem_changedLabels]
    exact hlabel
  have hrel : x ∈ relation P p X ↔ x ∈ relation Q p X := by
    simp only [mem_relation]
    constructor
    · intro h Y hYX
      rw [← hsame Y hYX]
      exact h Y hYX
    · intro h Y hYX
      rw [hsame Y hYX]
      exact h Y hYX
  rcases Finset.mem_symmDiff.mp hx with hx | hx
  · exact hx.2 (hrel.mp hx.1)
  · exact hx.2 (hrel.mpr hx.1)

/-- A changed lower domain witnesses a changed label on a proper selected subface. -/
theorem lowerDomain_relation_symmDiff_subset_biUnion (P Q : Labeling V s a)
    (p : Profile I s a) (X : Finset I) :
    lowerDomain (relation P p) X ∆ lowerDomain (relation Q p) X ⊆
      (Finset.univ.filter (fun Y : ↥(completeFaces (I := I) s) =>
        Y.val ⊆ X ∧ Y.val.card < X.card)).biUnion
        (fun Y => localCylinder X Y.val (changedLabels (P.label Y) (Q.label Y))) := by
  classical
  intro x hx
  by_contra hnot
  have hsame (Y : ↥(completeFaces (I := I) s)) (hYX : Y.val ⊆ X)
      (hcard : Y.val.card < X.card) :
      P.label Y (restrict hYX x) = Q.label Y (restrict hYX x) := by
    by_contra hlabel
    apply hnot
    refine Finset.mem_biUnion.mpr
      ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYX, hcard⟩, ?_⟩
    rw [mem_localCylinder_of_subset hYX, mem_changedLabels]
    exact hlabel
  have hdom : x ∈ lowerDomain (relation P p) X ↔ x ∈ lowerDomain (relation Q p) X := by
    simp only [mem_lowerDomain_relation_iff]
    constructor
    · intro h Y hYX hcard
      rw [← hsame Y hYX hcard]
      exact h Y hYX hcard
    · intro h Y hYX hcard
      rw [hsame Y hYX hcard]
      exact h Y hYX hcard
  rcases Finset.mem_symmDiff.mp hx with hx | hx
  · exact hx.2 (hdom.mp hx.1)
  · exact hx.2 (hdom.mpr hx.1)

private theorem local_edit_union_card_le (P Q : Labeling V s a) (X : Finset I)
    (T : Finset ↥(completeFaces (I := I) s)) (hT : ∀ Y ∈ T, Y.val ⊆ X) :
    (T.biUnion (fun Y => localCylinder X Y.val
      (changedLabels (P.label Y) (Q.label Y)))).card ≤
      ∑ Y ∈ T, (changedLabels (P.label Y) (Q.label Y)).card *
        Fintype.card (LocalVertices V (X \ Y.val)) := by
  classical
  refine Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl ?_)
  intro Y hY
  exact card_localCylinder (hT Y hY) _

private theorem local_edit_union_bound (P Q : Labeling V s a) (X : Finset I)
    (T : Finset ↥(completeFaces (I := I) s)) (hT : ∀ Y ∈ T, Y.val ⊆ X)
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (hedit : ∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
      η Y * Fintype.card (LocalVertices V Y.val)) :
    ((T.biUnion (fun Y => localCylinder X Y.val
      (changedLabels (P.label Y) (Q.label Y)))).card : ℝ) ≤
      (∑ Y ∈ T, η Y) * Fintype.card (LocalVertices V X) := by
  classical
  have hunion :
      ((T.biUnion (fun Y => localCylinder X Y.val
        (changedLabels (P.label Y) (Q.label Y)))).card : ℝ) ≤
      ∑ Y ∈ T, ((localCylinder X Y.val
        (changedLabels (P.label Y) (Q.label Y))).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := T)
      (t := fun Y => localCylinder X Y.val (changedLabels (P.label Y) (Q.label Y))))
  refine hunion.trans ?_
  calc
    _ ≤ ∑ Y ∈ T, η Y * Fintype.card (LocalVertices V X) :=
      Finset.sum_le_sum fun Y hY => localCylinder_edit_bound (hT Y hY) _ (hedit Y)
    _ = _ := (Finset.sum_mul ..).symm

theorem relation_symmDiff_card_le (P Q : Labeling V s a) (p : Profile I s a)
    (X : Finset I) :
    (relation P p X ∆ relation Q p X).card ≤
      ∑ Y ∈ (Finset.univ.filter (fun Y : ↥(completeFaces (I := I) s) => Y.val ⊆ X)),
        (changedLabels (P.label Y) (Q.label Y)).card *
          Fintype.card (LocalVertices V (X \ Y.val)) := by
  classical
  exact (Finset.card_le_card (relation_symmDiff_subset_biUnion P Q p X)).trans
    (local_edit_union_card_le P Q X _ (fun _ hY => (Finset.mem_filter.mp hY).2))

theorem lowerDomain_relation_symmDiff_card_le (P Q : Labeling V s a)
    (p : Profile I s a) (X : Finset I) :
    (lowerDomain (relation P p) X ∆ lowerDomain (relation Q p) X).card ≤
      ∑ Y ∈ (Finset.univ.filter (fun Y : ↥(completeFaces (I := I) s) =>
        Y.val ⊆ X ∧ Y.val.card < X.card)),
        (changedLabels (P.label Y) (Q.label Y)).card *
          Fintype.card (LocalVertices V (X \ Y.val)) := by
  classical
  exact (Finset.card_le_card (lowerDomain_relation_symmDiff_subset_biUnion P Q p X)).trans
    (local_edit_union_card_le P Q X _ (fun _ hY => (Finset.mem_filter.mp hY).2.1))

theorem relation_edit_bound (P Q : Labeling V s a) (p : Profile I s a)
    (X : Finset I) (η : ↥(completeFaces (I := I) s) → ℝ)
    (hedit : ∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
      η Y * Fintype.card (LocalVertices V Y.val)) :
    ((relation P p X ∆ relation Q p X).card : ℝ) ≤
      (∑ Y ∈ (Finset.univ.filter (fun Y : ↥(completeFaces (I := I) s) => Y.val ⊆ X)),
        η Y) * Fintype.card (LocalVertices V X) := by
  classical
  refine le_trans ?_ (local_edit_union_bound P Q X _
    (fun _ hY => (Finset.mem_filter.mp hY).2) η hedit)
  exact_mod_cast Finset.card_le_card (relation_symmDiff_subset_biUnion P Q p X)

/-- The higher-rank ambient loss is the sum of actual proper-subface edit proportions. -/
theorem lowerDomain_relation_edit_bound (P Q : Labeling V s a) (p : Profile I s a)
    (X : Finset I) (η : ↥(completeFaces (I := I) s) → ℝ)
    (hedit : ∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
      η Y * Fintype.card (LocalVertices V Y.val)) :
    ((lowerDomain (relation P p) X ∆ lowerDomain (relation Q p) X).card : ℝ) ≤
      (∑ Y ∈ (Finset.univ.filter (fun Y : ↥(completeFaces (I := I) s) =>
        Y.val ⊆ X ∧ Y.val.card < X.card)), η Y) * Fintype.card (LocalVertices V X) := by
  classical
  refine le_trans ?_ (local_edit_union_bound P Q X _
    (fun _ hY => (Finset.mem_filter.mp hY).2.1) η hedit)
  exact_mod_cast Finset.card_le_card (lowerDomain_relation_symmDiff_subset_biUnion P Q p X)

end SingletonTransfer.Regularity.ComplexPartition
