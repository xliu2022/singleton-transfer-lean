module

public import SingletonTransfer.Regularity.RegularityAmbientEdits
public import SingletonTransfer.Regularity.RefinedBoundaryRegularity
public import SingletonTransfer.Regularity.CliqueRegularityConversion
public import SingletonTransfer.Regularity.LabelEditBounds

/-!
# Actual face tests under changed lower boundaries

Intersecting a union of q face tests with a coherent lower boundary keeps
the same q. Thus simultaneous label and boundary edits preserve actual
cell regularity with explicit volume and edit budgets.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators symmDiff

universe u v

attribute [local instance] Classical.propDecidable

namespace FacePartition

variable {k q : ℕ} {I : Type u} [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)]

/-- Intersecting a q-test with one actual clique test keeps q unchanged. -/
theorem FaceTest.inter_one (hk : 0 < k) (e : Face k I)
    {A B : Finset (LocalVertices V e.val)}
    (hA : FaceTest q e A) (hB : FaceTest 1 e B) :
    FaceTest q e (A ∩ B) := by
  obtain ⟨S, hS, hSA⟩ := (faceTest_iff_testUnion hk e A).mp hA
  apply (faceTest_iff_testUnion hk e (A ∩ B)).mpr
  refine ⟨fun j => S j ∩ B, fun j => faceTest_one_inter hk e (hS j) hB, ?_⟩
  rw [← hSA]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
  tauto

end FacePartition

namespace ComplexPartition

open PartiteComplex

variable {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] {s : ℕ} {a : ℕ → ℕ}

omit [LinearOrder I] in
/-- Inside its boundary, a profile cell is exactly its own-label colour. -/
theorem regularOn_relation_iff_own_label (P : Labeling V s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s))
    (test : Finset (LocalVertices V X.val) → Prop) (d δ : ℝ) :
    RegularOn (relation P p X.val) (lowerDomain (relation P p) X.val) test d δ ↔
      RegularOn (labelCell (P.label X) (p X))
        (lowerDomain (relation P p) X.val) test d δ := by
  have hcell : relation P p X.val =
      labelCell (P.label X) (p X) ∩ lowerDomain (relation P p) X.val := by
    rw [relation_eq_filter_lowerDomain]
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, mem_labelCell]
    exact and_comm
  rw [hcell]
  exact regularOn_inter_ambient_iff

/-- Actual own-label changes and new boundary points together preserve
the cell's regularity. The boundary itself may change in both directions. -/
theorem regularOn_relation_of_label_and_boundary_edits
    (P Q : Labeling V s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) (hX : 2 ≤ X.val.card) (q : ℕ)
    {d d' δ ε β η σ ρ : ℝ}
    (h : RegularOn (relation P p X.val) (lowerDomain (relation P p) X.val)
      (FacePartition.FaceTest q (⟨X.val, rfl⟩ : Face X.val.card I)) d δ)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hΩ : (lowerDomain (relation Q p) X.val).Nonempty)
    (hvolume : ρ * (Fintype.card (LocalVertices V X.val) : ℝ) ≤
      (lowerDomain (relation Q p) X.val).card)
    (hboundary : (((lowerDomain (relation Q p) X.val) \
      (lowerDomain (relation P p) X.val)).card : ℝ) ≤
        β * Fintype.card (LocalVertices V X.val))
    (hlabels : ((changedLabels (P.label X) (Q.label X)).card : ℝ) ≤
      η * Fintype.card (LocalVertices V X.val))
    (hshift : |d - d'| ≤ σ)
    (hbudget : δ + β + η + σ ≤ ρ * ε ^ 2) :
    RegularOn (relation Q p X.val) (lowerDomain (relation Q p) X.val)
      (FacePartition.FaceTest q (⟨X.val, rfl⟩ : Face X.val.card I)) d' ε := by
  apply (regularOn_relation_iff_own_label Q p X _ d' ε).mpr
  have hold := (regularOn_relation_iff_own_label P p X _ d δ).mp h
  apply hold.edit_ambient_of_global_budget hd hδ hε hΩ ?_ hvolume hboundary ?_
    hshift hbudget
  · intro B hB
    exact hB.inter_one (by omega) _ (lowerDomain_isFaceTest P p _ hX (by omega))
  · refine le_trans ?_ hlabels
    exact_mod_cast Finset.card_le_card
      ((Finset.inter_subset_left :
        (labelCell (P.label X) (p X) ∆ labelCell (Q.label X) (p X)) ∩
          lowerDomain (relation Q p) X.val ⊆ _).trans
            (labelCell_symmDiff_subset_changedLabels _ _ _))

end ComplexPartition
end SingletonTransfer.Regularity
