module

public import SingletonTransfer.Regularity.ActualCellTransport
public import SingletonTransfer.Regularity.ColourPacking

/-!
# Deleting irregular and sparse actual cells

Cleaning retains precisely the original edges in regular cells whose
actual relative density exceeds the prescribed threshold. The deletion
budget is the actual irregular assignment count plus the threshold times
the whole assignment space. No factor for the number of labels appears.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {X : Type u} [Fintype X] [DecidableEq X] {A : Type v} [Fintype A]

/-- The original edge set is regular and dense on this exact label cell. -/
def regularDenseCell (p : X → A) (E : Finset X) (test : Finset X → Prop)
    (ε τ : ℝ) (a : A) : Prop :=
  RegularOn E (labelCell p a) test (relativeDensity E (labelCell p a)) ε ∧
    τ * ((labelCell p a).card : ℝ) < ((E ∩ labelCell p a).card : ℝ)

/-- Only original edges in regular dense cells survive. -/
def cleanCellAssignments (p : X → A) (E : Finset X) (test : Finset X → Prop)
    (ε τ : ℝ) : Finset X :=
  E.filter fun x => regularDenseCell p E test ε τ (p x)

omit [Fintype A] in
@[simp] theorem mem_cleanCellAssignments (p : X → A) (E : Finset X)
    (test : Finset X → Prop) (ε τ : ℝ) (x : X) :
    x ∈ cleanCellAssignments p E test ε τ ↔
      x ∈ E ∧ regularDenseCell p E test ε τ (p x) := by
  simp only [cleanCellAssignments, Finset.mem_filter]

omit [Fintype A] in
theorem cleanCellAssignments_subset (p : X → A) (E : Finset X)
    (test : Finset X → Prop) (ε τ : ℝ) :
    cleanCellAssignments p E test ε τ ⊆ E := Finset.filter_subset _ _

/-- The true deletion cost is independent of the number of partition labels. -/
theorem card_removed_cleanCellAssignments_le
    (p : X → A) (E : Finset X) (test : Finset X → Prop) (ε : ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ((E \ cleanCellAssignments p E test ε τ).card : ℝ) ≤
      τ * Fintype.card X + (irregularAssignments p E test ε).card := by
  let D := E \ cleanCellAssignments p E test ε τ
  let regular (a : A) := RegularOn E (labelCell p a) test
    (relativeDensity E (labelCell p a)) ε
  have hcell (a : A) : D ∩ labelCell p a =
      if regularDenseCell p E test ε τ a then ∅ else E ∩ labelCell p a := by
    ext x
    by_cases hpa : p x = a <;>
      by_cases hgood : regularDenseCell p E test ε τ a <;>
      simp [D, cleanCellAssignments, mem_labelCell, hpa, hgood]
  have hpoint (a : A) : ((D ∩ labelCell p a).card : ℝ) ≤
      τ * ((labelCell p a).card : ℝ) +
        if regular a then 0 else ((labelCell p a).card : ℝ) := by
    have hnonneg : 0 ≤ τ * ((labelCell p a).card : ℝ) := mul_nonneg hτ (Nat.cast_nonneg _)
    rw [hcell]
    by_cases hgood : regularDenseCell p E test ε τ a
    · simp only [hgood, ite_true, Finset.card_empty, Nat.cast_zero]
      exact add_nonneg hnonneg (by split <;> positivity)
    · simp only [hgood, ite_false]
      by_cases hreg : regular a
      · simp only [hreg, ite_true, add_zero]
        exact le_of_not_gt (fun h => hgood ⟨hreg, h⟩)
      · simp only [hreg, ite_false]
        exact le_add_of_nonneg_of_le hnonneg
          (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
  have hsumCells : (∑ a : A, ((labelCell p a).card : ℝ)) = Fintype.card X := by
    exact_mod_cast sum_labelCell_card p
  have hsumBad : (∑ a : A, if regular a then 0 else ((labelCell p a).card : ℝ)) =
      (irregularAssignments p E test ε).card := by
    have hnat : (∑ a ∈ Finset.univ.filter (fun a : A => ¬ regular a),
        (labelCell p a).card) = (irregularAssignments p E test ε).card := by
      have hfilter : (Finset.univ.filter fun x : X =>
          p x ∈ Finset.univ.filter (fun a : A => ¬ regular a)) =
            irregularAssignments p E test ε := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          mem_irregularAssignments, regular]
      simpa only [labelCell, hfilter] using
        Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset X)
          (Finset.univ.filter fun a : A => ¬ regular a) p
    have hreal : (∑ a ∈ Finset.univ.filter (fun a : A => ¬ regular a),
        ((labelCell p a).card : ℝ)) = (irregularAssignments p E test ε).card := by
      exact_mod_cast hnat
    simpa only [Finset.sum_filter, ite_not] using hreal
  have hsumD : (∑ a : A, ((D ∩ labelCell p a).card : ℝ)) = D.card := by
    have hnat : (∑ a : A, (D ∩ labelCell p a).card) = D.card := by
      have hf (a : A) : D ∩ labelCell p a = D.filter (fun x => p x = a) := by
        ext x
        simp only [Finset.mem_inter, mem_labelCell, Finset.mem_filter]
      simp_rw [hf]
      simpa only [Finset.mem_univ, Finset.filter_true]
        using Finset.sum_card_fiberwise_eq_card_filter D Finset.univ p
    exact_mod_cast hnat
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset A)) => hpoint a)
  simpa only [hsumD, Finset.sum_add_distrib, ← Finset.mul_sum, hsumCells, hsumBad] using hsum

end SingletonTransfer.Regularity
