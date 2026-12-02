module

public import SingletonTransfer.Regularity.ComplexPartition

/-!
# Coherent actual relations from complete profiles

A face relation remembers all selected labels on its subfaces, including
the face itself when its rank is selected. The resulting relations are
automatically coherent. Their complete-complex domain is exactly the
actual profile fiber, with no additional representation hypothesis.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  {s : ℕ} {a : ℕ → ℕ} [∀ i, Fintype (V i)]

/-- A profile cell on `X` retains the labels of all its selected subfaces. -/
def relation (P : Labeling V s a) (p : Profile I s a) (X : Finset I) :
    Finset (LocalVertices V X) :=
  Finset.univ.filter fun x =>
    ∀ Y : ↥(completeFaces (I := I) s), ∀ hYX : Y.val ⊆ X,
      P.label Y (LocalVertices.restrict hYX x) = p Y

@[simp] theorem mem_relation (P : Labeling V s a) (p : Profile I s a)
    (X : Finset I) (x : LocalVertices V X) :
    x ∈ relation P p X ↔
      ∀ Y : ↥(completeFaces (I := I) s), ∀ hYX : Y.val ⊆ X,
        P.label Y (LocalVertices.restrict hYX x) = p Y := by
  simp only [relation, Finset.mem_filter, Finset.mem_univ, true_and]

/-- All profile relations restrict into the corresponding smaller relations. -/
theorem restrict_mem_relation (P : Labeling V s a) (p : Profile I s a)
    {X Y : Finset I} (hYX : Y ⊆ X) {x : LocalVertices V X}
    (hx : x ∈ relation P p X) :
    LocalVertices.restrict hYX x ∈ relation P p Y := by
  apply (mem_relation P p Y _).mpr
  intro Z hZY
  rw [LocalVertices.restrict_restrict]
  exact (mem_relation P p X x).mp hx Z (hZY.trans hYX)

/-- Coherence is proved from actual labels, rather than assumed. -/
theorem relation_coherent (P : Labeling V s a) (p : Profile I s a) :
    ∀ X, relation P p X ⊆ lowerDomain (relation P p) X := by
  intro X x hx
  apply (mem_lowerDomain (relation P p) X x).mpr
  intro Y hYX _ _
  exact restrict_mem_relation P p hYX hx

/-- The lower domain remembers exactly the selected proper subface labels. -/
theorem mem_lowerDomain_relation_iff (P : Labeling V s a) (p : Profile I s a)
    (X : Finset I) (x : LocalVertices V X) :
    x ∈ lowerDomain (relation P p) X ↔
      ∀ Y : ↥(completeFaces (I := I) s), ∀ hYX : Y.val ⊆ X,
        Y.val.card < X.card → P.label Y (LocalVertices.restrict hYX x) = p Y := by
  constructor
  · intro hx Y hYX hcard
    have hYpos := ((mem_completeFaces s Y.val).mp Y.property).1
    have hY := (mem_lowerDomain (relation P p) X x).mp hx Y.val hYX hYpos hcard
    have h := (mem_relation P p Y.val _).mp hY Y (Finset.Subset.refl Y.val)
    simpa only [LocalVertices.restrict_refl] using h
  · intro hx
    apply (mem_lowerDomain (relation P p) X x).mpr
    intro Z hZX _ hZcard
    apply (mem_relation P p Z _).mpr
    intro Y hYZ
    rw [LocalVertices.restrict_restrict]
    exact hx Y (hYZ.trans hZX) ((Finset.card_le_card hYZ).trans_lt hZcard)

/-- On a selected face, its own label cuts a cell inside the actual lower domain. -/
theorem relation_eq_filter_lowerDomain (P : Labeling V s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) :
    relation P p X.val = (lowerDomain (relation P p) X.val).filter
      (fun x => P.label X x = p X) := by
  ext x
  rw [Finset.mem_filter]
  constructor
  · intro hx
    refine ⟨relation_coherent P p X.val hx, ?_⟩
    have h := (mem_relation P p X.val x).mp hx X (Finset.Subset.refl X.val)
    simpa only [LocalVertices.restrict_refl] using h
  · rintro ⟨hx, hlabel⟩
    apply (mem_relation P p X.val x).mpr
    intro Y hYX
    by_cases hcard : Y.val.card < X.val.card
    · exact (mem_lowerDomain_relation_iff P p X.val x).mp hx Y hYX hcard
    · have hXY : Y = X := Subtype.ext
        (Finset.eq_of_subset_of_card_le hYX (Nat.le_of_not_gt hcard))
      subst Y
      simpa only [LocalVertices.restrict_refl] using hlabel

/-- With one unary label, every unary relation retains the whole vertex class. -/
theorem relation_singleton_eq_univ (P : Labeling V s a) (p : Profile I s a)
    (ha : a 1 = 1) {X : Finset I} (hX : X.card = 1) :
    relation P p X = Finset.univ := by
  ext x
  simp only [mem_relation, Finset.mem_univ, iff_true]
  intro Y hYX
  have hYpos := ((mem_completeFaces s Y.val).mp Y.property).1
  have hYle := Finset.card_le_card hYX
  have hYcard : Y.val.card = 1 := by omega
  apply Fin.ext
  have hsize : a Y.val.card = 1 := by rw [hYcard, ha]
  have hlabel := (P.label Y (LocalVertices.restrict hYX x)).isLt.trans_eq hsize
  have hp := (p Y).isLt.trans_eq hsize
  omega

/-- Satisfying every profile relation is exactly realizing that profile. -/
theorem fiber_eq_globalDomain (P : Labeling V s a) (p : Profile I s a) :
    fiber P p = LocalVertices.globalDomain (relation P p) (completeFaces s) := by
  ext x
  rw [mem_fiber, LocalVertices.mem_globalDomain]
  constructor
  · intro hx X hX
    apply (mem_relation P p X _).mpr
    intro Y hYX
    rw [LocalVertices.restrict_globalRestrict]
    exact congrFun hx Y
  · intro hx
    funext X
    have h := (mem_relation P p X.val _).mp (hx X.val X.property) X
      (Finset.Subset.refl X.val)
    simpa only [LocalVertices.restrict_refl, ofAssignment_apply] using h

end SingletonTransfer.Regularity.ComplexPartition
