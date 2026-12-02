module

public import SingletonTransfer.Regularity.HierarchyFaceAbsorption
public import SingletonTransfer.Regularity.HierarchyFaceRegularity
public import SingletonTransfer.Regularity.ActualCellTransport

/-!
# Actual hierarchical outputs for host regularization

The refined face labels are absorbed into one coherent hierarchy, retaining
all original smaller-rank labels. Its actual top profile cells are exactly
the regularization polyads, so exceptional counts and density changes transfer
without loss. The newly refined codimension-one layer is not yet equitable.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v w

attribute [local instance] Classical.propDecidable

section Transport

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {k t u' : ℕ} {a : ℕ → ℕ}

/-- Absorption preserves the actual exceptional assignment set exactly. -/
theorem irregularAssignments_absorbFacePartition (P : Labeling V (k - 1) a)
    (Q : FacePartition k I V) (ht : ∀ X, Q.size X ≤ t)
    (hQ : Q.CapturesHierarchy P) (hk : 2 ≤ k) (e : Face k I)
    (E : Finset (LocalVertices V e.val)) (q : ℕ) (δ : ℝ) :
    irregularAssignments (ofAssignment ((P.absorbFacePartition Q ht).restrict e.val))
        E (FacePartition.FaceTest q e) δ =
      irregularAssignments (Q.profile e) E (FacePartition.FaceTest q e) δ :=
  irregularAssignments_eq_of_same_fibers
    (ofAssignment_absorbFacePartition_eq_iff P Q ht hQ hk e) E _ δ

/-- Density changes between two absorbed hierarchies are the exact
coarse/fine polyad density-change event. -/
theorem densityChangeAssignments_absorbFacePartition (P : Labeling V (k - 1) a)
    (Q R : FacePartition k I V) (ht : ∀ X, Q.size X ≤ t) (hu : ∀ X, R.size X ≤ u')
    (hQ : Q.CapturesHierarchy P) (hR : R.CapturesHierarchy P)
    (hk : 2 ≤ k) (e : Face k I) (E : Finset (LocalVertices V e.val)) (η : ℝ) :
    densityChangeAssignments
        (ofAssignment ((P.absorbFacePartition Q ht).restrict e.val))
        (ofAssignment ((P.absorbFacePartition R hu).restrict e.val)) E η =
      FacePartition.densityChangeSet Q R e E η := by
  rw [densityChangeAssignments_eq_of_same_fibers
    (ofAssignment_absorbFacePartition_eq_iff P Q ht hQ hk e)
    (ofAssignment_absorbFacePartition_eq_iff P R hu hR hk e)]
  exact FacePartition.densityChangeAssignments_profile Q R e E η

end Transport

/-- Uniform host-family regularization produces a genuine coherent hierarchy.
Every rank below the replaced layer retains its actual label values, and the
new hierarchy's own exceptional assignments satisfy the requested budget. -/
theorem exists_host_hierarchy_regularity_bound (k : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (a : ℕ → ℕ) (c : ℕ) (hk : 2 ≤ k)
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (J : Type w) [Fintype J], Fintype.card J ≤ c →
        ∀ (P₀ : Labeling V (k - 1) a)
          (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)),
          ∃ (Q : FacePartition k I V) (R : Labeling V (k - 1) (absorbedAlphabet a k t)),
            (∀ X, Q.size X ≤ t) ∧ R.Refines P₀ ∧
            (∀ X : ↥(completeFaces (I := I) (k - 1)), X.val.card < k - 1 →
              ∀ x, (R.label X x).val = (P₀.label X x).val) ∧
            (∀ e : Face k I, ∀ x : LocalVertices V e.val,
              fiber (R.restrict e.val) (ofAssignment (R.restrict e.val) x) =
                Q.cell e (Q.profile e x)) ∧
            (∀ j e,
              ((irregularAssignments (ofAssignment (R.restrict e.val)) (E j e)
                (FacePartition.FaceTest (r Q.size) e) δ).card : ℝ) /
                  Fintype.card (LocalVertices V e.val) < δ) := by
  obtain ⟨t, ht, h⟩ := exists_hierarchy_face_regularity_bound k I a c r hδ
  refine ⟨t, ht, ?_⟩
  intro V _ _ J _ hJ P₀ E
  obtain ⟨Q, hQ, hsize, hgood⟩ := h V J hJ P₀ E
  refine ⟨Q, P₀.absorbFacePartition Q hsize, hsize,
    absorbFacePartition_refines P₀ Q hsize hQ, ?_,
    fun e x => fiber_absorbFacePartition_eq_cell P₀ Q hsize hQ hk e x, ?_⟩
  · intro X hX x
    rw [label_absorbFacePartition_lower P₀ Q hsize X hX x]
    rfl
  · intro j e
    rw [irregularAssignments_absorbFacePartition P₀ Q hsize hQ hk e,
      ← Q.badMass_eq_irregularAssignments_card_div]
    exact hgood j e

/-- The actual coarse/fine hierarchy pair retains the initial hierarchy,
refines in the correct direction, regularizes the host family, and preserves
densities outside one summed actual-assignment budget. -/
theorem exists_two_scale_host_hierarchy_bound (k : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (a : ℕ → ℕ) (c : ℕ) (hk : 2 ≤ k)
    (r : (Face (k - 1) I → ℕ) → (Face (k - 1) I → ℕ) → ℕ)
    (δ : (Face (k - 1) I → ℕ) → ℝ) (hδ : ∀ b, 0 < δ b)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (J : Type w) [Fintype J], Fintype.card J ≤ c →
        ∀ (P₀ : Labeling V (k - 1) a)
          (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)),
          ∃ (P Q : FacePartition k I V)
            (C D : Labeling V (k - 1) (absorbedAlphabet a k t)),
            (∀ X, P.size X ≤ t) ∧ (∀ X, Q.size X ≤ t) ∧
            C.Refines P₀ ∧ D.Refines C ∧
            (∀ X : ↥(completeFaces (I := I) (k - 1)), X.val.card < k - 1 →
              ∀ x, (C.label X x).val = (P₀.label X x).val ∧
                (D.label X x).val = (P₀.label X x).val) ∧
            (∀ e : Face k I, ∀ x : LocalVertices V e.val,
              fiber (C.restrict e.val) (ofAssignment (C.restrict e.val) x) =
                P.cell e (P.profile e x) ∧
              fiber (D.restrict e.val) (ofAssignment (D.restrict e.val) x) =
                Q.cell e (Q.profile e x)) ∧
            (∀ j e,
              ((irregularAssignments (ofAssignment (D.restrict e.val)) (E j e)
                (FacePartition.FaceTest (r P.size Q.size) e) (δ P.size)).card : ℝ) /
                  Fintype.card (LocalVertices V e.val) < δ P.size) ∧
            (∑ j, ∑ e : Face k I,
              ((densityChangeAssignments (ofAssignment (C.restrict e.val))
                (ofAssignment (D.restrict e.val)) (E j e) η).card : ℝ) /
                  Fintype.card (LocalVertices V e.val)) ≤ ε := by
  obtain ⟨t, ht, h⟩ := exists_hierarchy_two_scale_density_bound k I a c r δ hδ hε hη
  refine ⟨t, ht, ?_⟩
  intro V _ _ J _ hJ P₀ E
  obtain ⟨P, Q, hP₀, hQ₀, hQP, hP, hQ, hreg, hchange⟩ := h V J hJ P₀ E
  refine ⟨P, Q, P₀.absorbFacePartition P hP, P₀.absorbFacePartition Q hQ, hP, hQ,
    absorbFacePartition_refines P₀ P hP hP₀,
    absorbFacePartition_refines_absorbFacePartition P₀ P Q hP hQ hQP, ?_, ?_, ?_, ?_⟩
  · intro X hX x
    rw [label_absorbFacePartition_lower P₀ P hP X hX x,
      label_absorbFacePartition_lower P₀ Q hQ X hX x]
    exact ⟨rfl, rfl⟩
  · intro e x
    exact ⟨fiber_absorbFacePartition_eq_cell P₀ P hP hP₀ hk e x,
      fiber_absorbFacePartition_eq_cell P₀ Q hQ hQ₀ hk e x⟩
  · intro j e
    rw [irregularAssignments_absorbFacePartition P₀ Q hQ hQ₀ hk e,
      ← Q.badMass_eq_irregularAssignments_card_div]
    exact hreg j e
  · simp_rw [densityChangeAssignments_absorbFacePartition P₀ P Q hP hQ hP₀ hQ₀ hk]
    exact hchange

end SingletonTransfer.Regularity.ComplexPartition
