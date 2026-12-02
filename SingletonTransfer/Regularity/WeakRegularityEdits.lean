module

public import SingletonTransfer.Regularity.ActualCellTransport
public import SingletonTransfer.Regularity.LabelEditBounds

/-!
# Weak regularity after actual source edits

The partition is fixed, while the actual source relation or colour map may
change. A cell containing more than an `η` fraction of edits is charged to
the actual edited points in that cell. Their disjointness bounds the total
mass of such cells without a label-count or minimum-volume factor.

On every remaining cell, regularity transfers to the new actual density.
Consequently the new weak exceptional mass is at most the old exceptional
mass plus the edited fraction divided by `η`. The common exceptional event
also works for all colours, so source edits are paid once in the union.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators symmDiff

universe u v w

attribute [local instance] Classical.propDecidable

section Local

variable {X : Type u} [DecidableEq X]

/-- Local source edits preserve regularity at the new actual density.
The ambient set and the test family stay fixed, including empty ambients. -/
theorem RegularOn.edit_at_actual_density
    {E F Ω : Finset X} {test : Finset X → Prop} {δ ε η : ℝ}
    (h : RegularOn E Ω test (relativeDensity E Ω) δ)
    (hδε : δ ≤ ε) (hε : 0 < ε) (hη : 0 ≤ η)
    (hedit : (((E ∆ F) ∩ Ω).card : ℝ) ≤ η * Ω.card)
    (hbudget : δ + η + η / ε ≤ ε) :
    RegularOn F Ω test (relativeDensity F Ω) ε := by
  have hshift : |relativeDensity E Ω - relativeDensity F Ω| ≤ η := by
    simpa only [div_one] using relativeDensity_edit_le (ε := 1) hη
      (by norm_num) (Finset.Subset.refl Ω) (by simp) hedit
  exact h.edit_density hδε hε hη hedit hshift hbudget

end Local

section Assignments

variable {X : Type u} {A : Type v} [Fintype X] [DecidableEq X] [Fintype A]

omit [Fintype A] in
/-- Increasing the allowed regularity error can only remove actual
exceptional assignments. -/
theorem irregularAssignments_mono_error (p : X → A) (E : Finset X)
    (test : Finset X → Prop) {δ ε : ℝ} (hδε : δ ≤ ε) :
    irregularAssignments p E test ε ⊆ irregularAssignments p E test δ := by
  intro x hx
  apply (mem_irregularAssignments p E test δ x).mpr
  intro h
  exact (mem_irregularAssignments p E test ε x).mp hx (h.mono_error hδε)

/-- Actual points in cells containing more than an `η` fraction of `S`.
Unused labels do not contribute any points. -/
def heavyCellAssignments (p : X → A) (S : Finset X) (η : ℝ) : Finset X :=
  Finset.univ.filter fun x =>
    η * ((labelCell p (p x)).card : ℝ) < (S ∩ labelCell p (p x)).card

omit [Fintype A] in
@[simp] theorem mem_heavyCellAssignments (p : X → A) (S : Finset X)
    (η : ℝ) (x : X) :
    x ∈ heavyCellAssignments p S η ↔
      η * ((labelCell p (p x)).card : ℝ) < (S ∩ labelCell p (p x)).card := by
  simp only [heavyCellAssignments, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Charging every heavy cell to its own edited points introduces no
factor for the number of cells. This count includes an empty space. -/
theorem mul_card_heavyCellAssignments_le (p : X → A) (S : Finset X) (η : ℝ) :
    η * ((heavyCellAssignments p S η).card : ℝ) ≤ S.card := by
  classical
  let B : Finset A := Finset.univ.filter fun a =>
    η * ((labelCell p a).card : ℝ) < (S ∩ labelCell p a).card
  have hcard : (heavyCellAssignments p S η).card =
      ∑ a ∈ B, (labelCell p a).card := by
    have hfilter : (Finset.univ.filter fun x : X => p x ∈ B) =
        heavyCellAssignments p S η := by
      ext x
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_heavyCellAssignments]
    symm
    simpa only [labelCell, hfilter] using
      Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset X) B p
  have hsum : ∑ a : A, (S ∩ labelCell p a).card = S.card := by
    have hf (a : A) : S ∩ labelCell p a = S.filter (fun x => p x = a) := by
      ext x
      simp only [Finset.mem_inter, mem_labelCell, Finset.mem_filter]
    simp_rw [hf]
    simpa only [Finset.mem_univ, Finset.filter_true] using
      Finset.sum_card_fiberwise_eq_card_filter S Finset.univ p
  have hcardR : ((heavyCellAssignments p S η).card : ℝ) =
      ∑ a ∈ B, ((labelCell p a).card : ℝ) := by exact_mod_cast hcard
  have hsumR : (∑ a : A, ((S ∩ labelCell p a).card : ℝ)) = S.card := by
    exact_mod_cast hsum
  calc
    _ = ∑ a ∈ B, η * ((labelCell p a).card : ℝ) := by rw [hcardR, Finset.mul_sum]
    _ ≤ ∑ a ∈ B, ((S ∩ labelCell p a).card : ℝ) :=
      Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2.le
    _ ≤ ∑ a : A, ((S ∩ labelCell p a).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := hsumR

theorem card_heavyCellAssignments_le (p : X → A) (S : Finset X)
    {η : ℝ} (hη : 0 < η) :
    ((heavyCellAssignments p S η).card : ℝ) ≤ (S.card : ℝ) / η := by
  apply (le_div_iff₀ hη).mpr
  simpa only [mul_comm] using mul_card_heavyCellAssignments_le p S η

omit [Fintype A] in
/-- A newly irregular actual point either was irregular already or lies
in a cell containing too many source edits. -/
theorem irregularAssignments_edit_subset (p : X → A) (E F : Finset X)
    (test : Finset X → Prop) {δ ε η : ℝ}
    (hδε : δ ≤ ε) (hε : 0 < ε) (hη : 0 ≤ η)
    (hbudget : δ + η + η / ε ≤ ε) :
    irregularAssignments p F test ε ⊆
      irregularAssignments p E test δ ∪ heavyCellAssignments p (E ∆ F) η := by
  intro x hx
  by_cases hold : x ∈ irregularAssignments p E test δ
  · exact Finset.mem_union_left _ hold
  · apply Finset.mem_union_right _
    by_contra hheavy
    have hregular := not_not.mp ((mem_irregularAssignments p E test δ x).not.mp hold)
    have hedit : (((E ∆ F) ∩ labelCell p (p x)).card : ℝ) ≤
        η * (labelCell p (p x)).card :=
      le_of_not_gt ((mem_heavyCellAssignments p (E ∆ F) η x).not.mp hheavy)
    exact (mem_irregularAssignments p F test ε x).mp hx
      (hregular.edit_at_actual_density hδε hε hη hedit hbudget)

/-- Actual weak exceptional counts are stable under source edits, with no
cell-volume premise and no number-of-labels loss. -/
theorem card_irregularAssignments_edit_le (p : X → A) (E F : Finset X)
    (test : Finset X → Prop) {δ ε η : ℝ}
    (hδε : δ ≤ ε) (hε : 0 < ε) (hη : 0 < η)
    (hbudget : δ + η + η / ε ≤ ε) :
    ((irregularAssignments p F test ε).card : ℝ) ≤
      (irregularAssignments p E test δ).card + ((E ∆ F).card : ℝ) / η := by
  have hcount : (irregularAssignments p F test ε).card ≤
      (irregularAssignments p E test δ).card + (heavyCellAssignments p (E ∆ F) η).card :=
    (Finset.card_le_card (irregularAssignments_edit_subset p E F test
      hδε hε hη.le hbudget)).trans (Finset.card_union_le _ _)
  exact (Nat.cast_le.mpr hcount).trans (by
    push_cast
    exact add_le_add le_rfl (card_heavyCellAssignments_le p (E ∆ F) hη))

variable {C : Type w} [Fintype C]

/-- The actual union of cells that fail regularity for at least one colour. -/
def irregularColourAssignments (p : X → A) (f : X → C)
    (test : Finset X → Prop) (δ : ℝ) : Finset X :=
  Finset.univ.biUnion fun j : C => irregularAssignments p (labelCell f j) test δ

omit [Fintype A] in
/-- All colours share one heavy-edit event. Taking the union does not
multiply the edit charge by the number of source colours. -/
theorem irregularColourAssignments_edit_subset (p : X → A) (f g : X → C)
    (test : Finset X → Prop) {δ ε η : ℝ}
    (hδε : δ ≤ ε) (hε : 0 < ε) (hη : 0 ≤ η)
    (hbudget : δ + η + η / ε ≤ ε) :
    irregularColourAssignments p g test ε ⊆
      irregularColourAssignments p f test δ ∪
        heavyCellAssignments p (changedLabels f g) η := by
  intro x hx
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
  by_cases hold : x ∈ irregularColourAssignments p f test δ
  · exact Finset.mem_union_left _ hold
  · apply Finset.mem_union_right _
    by_contra hheavy
    have holdj : x ∉ irregularAssignments p (labelCell f j) test δ := by
      intro hxj
      exact hold (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩)
    have hregular := not_not.mp
      ((mem_irregularAssignments p (labelCell f j) test δ x).not.mp holdj)
    have hedit : ((changedLabels f g ∩ labelCell p (p x)).card : ℝ) ≤
        η * (labelCell p (p x)).card :=
      le_of_not_gt ((mem_heavyCellAssignments p (changedLabels f g) η x).not.mp hheavy)
    exact (mem_irregularAssignments p (labelCell g j) test ε x).mp hj
      (hregular.edit_at_actual_density hδε hε hη (labelCell_edit_budget hedit j) hbudget)

/-- The all-colour weak exceptional count pays the actual source edit set
once, independently of both label and colour counts. -/
theorem card_irregularColourAssignments_edit_le (p : X → A) (f g : X → C)
    (test : Finset X → Prop) {δ ε η : ℝ}
    (hδε : δ ≤ ε) (hε : 0 < ε) (hη : 0 < η)
    (hbudget : δ + η + η / ε ≤ ε) :
    ((irregularColourAssignments p g test ε).card : ℝ) ≤
      (irregularColourAssignments p f test δ).card +
        ((changedLabels f g).card : ℝ) / η := by
  have hcount : (irregularColourAssignments p g test ε).card ≤
      (irregularColourAssignments p f test δ).card +
        (heavyCellAssignments p (changedLabels f g) η).card :=
    (Finset.card_le_card (irregularColourAssignments_edit_subset p f g test
      hδε hε hη.le hbudget)).trans (Finset.card_union_le _ _)
  exact (Nat.cast_le.mpr hcount).trans (by
    push_cast
    exact add_le_add le_rfl (card_heavyCellAssignments_le p (changedLabels f g) hη))

end Assignments

namespace FacePartition

variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)]

/-- Weak exceptional mass decreases with the allowed regularity error. -/
theorem badMass_mono_error (P : FacePartition k I V) (e : Face k I)
    (E : Finset (LocalVertices V e.val)) (q : ℕ) {δ ε : ℝ} (hδε : δ ≤ ε) :
    P.badMass e E q ε ≤ P.badMass e E q δ := by
  rw [P.badMass_eq_irregularAssignments_card_div, P.badMass_eq_irregularAssignments_card_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card
    (irregularAssignments_mono_error (P.profile e) E (FaceTest q e) hδε)

/-- A fixed actual face partition retains weak regularity after editing
the host relation. The normalization is by actual crossing assignments. -/
theorem badMass_source_edit_le (P : FacePartition k I V) (e : Face k I)
    (E F : Finset (LocalVertices V e.val)) (q : ℕ) {δ ε η : ℝ}
    (hδε : δ ≤ ε) (hε : 0 < ε) (hη : 0 < η)
    (hbudget : δ + η + η / ε ≤ ε) :
    P.badMass e F q ε ≤ P.badMass e E q δ +
      (((E ∆ F).card : ℝ) / Fintype.card (LocalVertices V e.val)) / η := by
  rw [P.badMass_eq_irregularAssignments_card_div, P.badMass_eq_irregularAssignments_card_div]
  calc
    _ ≤ ((irregularAssignments (P.profile e) E (FaceTest q e) δ).card +
        ((E ∆ F).card : ℝ) / η) / Fintype.card (LocalVertices V e.val) :=
      div_le_div_of_nonneg_right
        (card_irregularAssignments_edit_le (P.profile e) E F (FaceTest q e)
          hδε hε hη hbudget) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Each actual source colour inherits the same weak-regularity edit bound. -/
theorem badMass_colour_edit_le (P : FacePartition k I V) (e : Face k I)
    {C : Type w} (f g : LocalVertices V e.val → C) (j : C) (q : ℕ)
    {δ ε η : ℝ} (hδε : δ ≤ ε) (hε : 0 < ε) (hη : 0 < η)
    (hbudget : δ + η + η / ε ≤ ε) :
    P.badMass e (labelCell g j) q ε ≤ P.badMass e (labelCell f j) q δ +
      (((changedLabels f g).card : ℝ) / Fintype.card (LocalVertices V e.val)) / η := by
  refine (P.badMass_source_edit_le e (labelCell f j) (labelCell g j) q
    hδε hε hη hbudget).trans ?_
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ hη.le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (labelCell_symmDiff_subset_changedLabels f g j)

/-- An explicit sufficient perturbation scale: weak error `ε/2` survives
as weak error `ε` after editing at most `ε³/(4(ε+1))` of actual assignments.
There is no assumption that `ε ≤ 1`. -/
theorem badMass_colour_edit_le_of_cubic_budget
    (P : FacePartition k I V) (e : Face k I) {C : Type w}
    (f g : LocalVertices V e.val → C) (j : C) (q : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hold : P.badMass e (labelCell f j) q (ε / 2) ≤ ε / 2)
    (hedit : ((changedLabels f g).card : ℝ) /
      Fintype.card (LocalVertices V e.val) ≤ ε ^ 3 / (4 * (ε + 1))) :
    P.badMass e (labelCell g j) q ε ≤ ε := by
  let η : ℝ := ε ^ 2 / (2 * (ε + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hden : ε + 1 ≠ 0 := ne_of_gt (by linarith : 0 < ε + 1)
  have hbudget : ε / 2 + η + η / ε = ε := by
    dsimp [η]
    field_simp
    ring
  have hcharge : (((changedLabels f g).card : ℝ) /
      Fintype.card (LocalVertices V e.val)) / η ≤ ε / 2 := by
    apply (div_le_iff₀ hη).mpr
    refine hedit.trans_eq ?_
    dsimp [η]
    field_simp
    ring
  have h := P.badMass_colour_edit_le e f g j q (by linarith : ε / 2 ≤ ε)
    hε hη hbudget.le
  linarith

end FacePartition

end SingletonTransfer.Regularity
