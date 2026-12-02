module

public import SingletonTransfer.Regularity.VertexClassRegularity
public import SingletonTransfer.Regularity.ComplexRefinement
public import SingletonTransfer.Regularity.RankRegularity

/-!
# Actual hierarchy labels on vertex subclasses

Restricting each vertex class pulls back every original label. Complete
profiles, actual cells, lower boundaries and label refinements commute with
this construction. Lower regularity follows from the explicit boundary-volume
budgets; exact equitable sizes are not a restriction invariant.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v} {W : I → Type w}
  {s : ℕ} {a b : ℕ → ℕ}

/-- Retain each actual old face label on the specified vertex subclasses. -/
def Labeling.vertexPullback (P : Labeling V s a) (ι : ∀ i, W i ↪ V i) : Labeling W s a where
  label X x := P.label X (mapEmbedding ι X.val x)

@[simp] theorem label_vertexPullback (P : Labeling V s a) (ι : ∀ i, W i ↪ V i)
    (X : ↥(completeFaces (I := I) s)) (x : LocalVertices W X.val) :
    (P.vertexPullback ι).label X x = P.label X (mapEmbedding ι X.val x) := rfl

/-- A restricted assignment has exactly the profile of its actual old image. -/
@[simp] theorem ofAssignment_vertexPullback (P : Labeling V s a) (ι : ∀ i, W i ↪ V i)
    (x : ∀ i, W i) :
    ofAssignment (P.vertexPullback ι) x = ofAssignment P (fun i => ι i (x i)) := rfl

/-- Exact old-label retention survives restriction of all vertex classes. -/
theorem Labeling.Refines.vertexPullback {P : Labeling V s a} {Q : Labeling V s b}
    (hQP : Q.Refines P) (ι : ∀ i, W i ↪ V i) :
    (Q.vertexPullback ι).Refines (P.vertexPullback ι) := by
  intro X x y h
  exact hQP X h

variable [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]

/-- The actual restricted profile fiber is the preimage of its old fiber. -/
theorem fiber_vertexPullback (P : Labeling V s a) (ι : ∀ i, W i ↪ V i)
    (p : Profile I s a) :
    fiber (P.vertexPullback ι) p =
      Finset.univ.filter (fun x : ∀ i, W i => (fun i => ι i (x i)) ∈ fiber P p) := by
  ext x
  simp only [mem_fiber, ofAssignment_vertexPullback, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Image fibers are exactly the old fibers lying in the product of subclasses. -/
theorem image_fiber_vertexPullback (P : Labeling V s a) (ι : ∀ i, W i ↪ V i)
    (p : Profile I s a) :
    (fiber (P.vertexPullback ι) p).image (fun x i => ι i (x i)) =
      fiber P p ∩ Finset.univ.image (fun (x : ∀ i, W i) i => ι i (x i)) := by
  ext y
  simp only [Finset.mem_image, mem_fiber, ofAssignment_vertexPullback,
    Finset.mem_inter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x, rfl⟩
  · rintro ⟨hy, x, rfl⟩
    exact ⟨x, hy, rfl⟩

/-- Coherent actual relations commute with restriction at every rank. -/
@[simp] theorem relation_vertexPullback (P : Labeling V s a) (ι : ∀ i, W i ↪ V i)
    (p : Profile I s a) :
    relation (P.vertexPullback ι) p = vertexPullbackRelations ι (relation P p) := by
  funext X
  ext x
  simp only [mem_relation, mem_vertexPullbackRelations, label_vertexPullback,
    mapEmbedding_apply, restrict_mapVertices]

/-- The new actual lower boundary is the exact preimage of the old one. -/
theorem lowerDomain_vertexPullback (P : Labeling V s a) (ι : ∀ i, W i ↪ V i)
    (p : Profile I s a) (X : Finset I) :
    lowerDomain (relation (P.vertexPullback ι) p) X =
      vertexPullbackRelations ι (lowerDomain (relation P p)) X := by
  rw [relation_vertexPullback, lowerDomain_vertexPullbackRelations]

/-- The boundary volume is the old boundary's actual intersection with the box. -/
theorem card_lowerDomain_vertexPullback (P : Labeling V s a) (ι : ∀ i, W i ↪ V i)
    (p : Profile I s a) (X : Finset I) :
    (lowerDomain (relation (P.vertexPullback ι) p) X).card =
      (lowerDomain (relation P p) X ∩ vertexBox ι X).card := by
  rw [lowerDomain_vertexPullback, card_vertexPullbackRelations]

variable [LinearOrder I]

/-- Rankwise actual boundary-volume budgets give regularity of the entire
restricted hierarchy. The new target densities remain the same reciprocals. -/
theorem RegularCells.vertexPullback {P : Labeling V s a} {q : Finset I → ℕ}
    {δ : ℕ → ℝ} (hP : RegularCells P q δ) (ι : ∀ i, W i ↪ V i)
    (α : ℕ → ℝ)
    (hδ : ∀ j, 2 ≤ j → j ≤ s → 0 ≤ δ j)
    (hα : ∀ j, 2 ≤ j → j ≤ s → 0 < α j)
    (hα1 : ∀ j, 2 ≤ j → j ≤ s → α j ≤ 1)
    (hvolume : ∀ p : Profile I s a, ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s →
      (lowerDomain (relation (P.vertexPullback ι) p) X).Nonempty →
      α X.card * ((lowerDomain (relation P p) X).card : ℝ) ≤
        (lowerDomain (relation (P.vertexPullback ι) p) X).card) :
    RegularCells (P.vertexPullback ι) q (fun j => δ j / α j) := by
  rw [regularCells_iff_faceTest] at hP ⊢
  intro p X hX hXs hΩ
  have hΩold : (lowerDomain (relation P p) X).Nonempty := by
    obtain ⟨x, hx⟩ := hΩ
    rw [lowerDomain_vertexPullback, mem_vertexPullbackRelations] at hx
    exact ⟨mapEmbedding ι X x, hx⟩
  have hv := hvolume p X hX hXs hΩ
  rw [relation_vertexPullback] at hv ⊢
  exact regularOn_vertexPullbackRelations ι (relation P p) X hX (hP p X hX hXs hΩold)
    (hδ X.card hX hXs) (hα X.card hX hXs) (hα1 X.card hX hXs) hv

end SingletonTransfer.Regularity.ComplexPartition
