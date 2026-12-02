module

public import SingletonTransfer.Regularity.ComplexDomains

/-!
# Actual assignments on vertex subclasses

An injection in each vertex class gives an injection of local assignments.
Relations and all their lower conditions pull back exactly. Their images are
the original relations intersected with the product of the chosen subclasses.
Empty subclasses and faces are allowed throughout these identities.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w

attribute [local instance] Classical.propDecidable

namespace LocalVertices

variable {I : Type u} {V : I → Type v} {W : I → Type w}

/-- Apply one actual vertex map in each coordinate of a local assignment. -/
def mapVertices (ι : ∀ i, W i → V i) (X : Finset I)
    (x : LocalVertices W X) : LocalVertices V X := fun i => ι i.val (x i)

@[simp] theorem mapVertices_apply (ι : ∀ i, W i → V i) (X : Finset I)
    (x : LocalVertices W X) (i : X) : mapVertices ι X x i = ι i.val (x i) := rfl

@[simp] theorem restrict_mapVertices (ι : ∀ i, W i → V i) {X Y : Finset I}
    (hXY : X ⊆ Y) (x : LocalVertices W Y) :
    restrict hXY (mapVertices ι Y x) = mapVertices ι X (restrict hXY x) := rfl

@[simp] theorem mapVertices_globalRestrict (ι : ∀ i, W i → V i)
    (x : ∀ i, W i) (X : Finset I) :
    mapVertices ι X (globalRestrict x X) = globalRestrict (fun i => ι i (x i)) X := rfl

theorem mapVertices_injective (ι : ∀ i, W i → V i)
    (hι : ∀ i, Function.Injective (ι i)) (X : Finset I) :
    Function.Injective (mapVertices ι X) := by
  intro x y h
  funext i
  exact hι i.val (congrFun h i)

/-- Coordinate injections embed the actual local assignment space. -/
def mapEmbedding (ι : ∀ i, W i ↪ V i) (X : Finset I) :
    LocalVertices W X ↪ LocalVertices V X where
  toFun := mapVertices (fun i => ι i) X
  inj' := mapVertices_injective (fun i => ι i) (fun i => (ι i).injective) X

@[simp] theorem mapEmbedding_apply (ι : ∀ i, W i ↪ V i) (X : Finset I)
    (x : LocalVertices W X) : mapEmbedding ι X x = mapVertices (fun i => ι i) X x := rfl

variable [∀ i, Fintype (W i)]

/-- The actual product of the chosen vertex subclasses in an old face. -/
def vertexBox (ι : ∀ i, W i ↪ V i) (X : Finset I) : Finset (LocalVertices V X) :=
  Finset.univ.image (mapEmbedding ι X)

@[simp] theorem mem_vertexBox (ι : ∀ i, W i ↪ V i) (X : Finset I)
    (a : LocalVertices V X) :
    a ∈ vertexBox ι X ↔ ∃ x : LocalVertices W X, mapEmbedding ι X x = a := by
  simp only [vertexBox, Finset.mem_image, Finset.mem_univ, true_and]

theorem card_vertexBox (ι : ∀ i, W i ↪ V i) (X : Finset I) :
    (vertexBox ι X).card = Fintype.card (LocalVertices W X) := by
  rw [vertexBox, Finset.card_image_of_injective _ (mapEmbedding ι X).injective,
    Finset.card_univ]

end LocalVertices

namespace PartiteComplex

open LocalVertices

variable {I : Type u} [DecidableEq I] {V : I → Type v} {W : I → Type w}
  [∀ i, Fintype (W i)]

/-- Restrict actual face relations to the specified vertex subclasses. -/
def vertexPullbackRelations (ι : ∀ i, W i ↪ V i)
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (X : Finset I) :
    Finset (LocalVertices W X) :=
  Finset.univ.filter fun x => mapEmbedding ι X x ∈ R X

@[simp] theorem mem_vertexPullbackRelations (ι : ∀ i, W i ↪ V i)
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (X : Finset I)
    (x : LocalVertices W X) :
    x ∈ vertexPullbackRelations ι R X ↔ mapEmbedding ι X x ∈ R X := by
  simp only [vertexPullbackRelations, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The image of a restricted relation is exactly its old part in the box. -/
theorem image_vertexPullbackRelations (ι : ∀ i, W i ↪ V i)
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (X : Finset I) :
    (vertexPullbackRelations ι R X).image (mapEmbedding ι X) = R X ∩ vertexBox ι X := by
  ext a
  simp only [Finset.mem_image, mem_vertexPullbackRelations, Finset.mem_inter, mem_vertexBox]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x, rfl⟩
  · rintro ⟨ha, x, rfl⟩
    exact ⟨x, ha, rfl⟩

theorem card_vertexPullbackRelations (ι : ∀ i, W i ↪ V i)
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (X : Finset I) :
    (vertexPullbackRelations ι R X).card = (R X ∩ vertexBox ι X).card := by
  rw [← image_vertexPullbackRelations,
    Finset.card_image_of_injective _ (mapEmbedding ι X).injective]

variable [∀ i, Fintype (V i)]

/-- Every proper-face condition commutes with restriction of vertex classes. -/
@[simp] theorem mem_lowerDomain_vertexPullbackRelations (ι : ∀ i, W i ↪ V i)
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (X : Finset I)
    (x : LocalVertices W X) :
    x ∈ lowerDomain (vertexPullbackRelations ι R) X ↔
      mapEmbedding ι X x ∈ lowerDomain R X := by
  simp only [mem_lowerDomain, mem_vertexPullbackRelations,
    mapEmbedding_apply, restrict_mapVertices]

theorem lowerDomain_vertexPullbackRelations (ι : ∀ i, W i ↪ V i)
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (X : Finset I) :
    lowerDomain (vertexPullbackRelations ι R) X =
      vertexPullbackRelations ι (lowerDomain R) X := by
  ext x
  rw [mem_lowerDomain_vertexPullbackRelations, mem_vertexPullbackRelations]

theorem image_lowerDomain_vertexPullbackRelations (ι : ∀ i, W i ↪ V i)
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (X : Finset I) :
    (lowerDomain (vertexPullbackRelations ι R) X).image (mapEmbedding ι X) =
      lowerDomain R X ∩ vertexBox ι X := by
  rw [lowerDomain_vertexPullbackRelations, image_vertexPullbackRelations]

theorem card_lowerDomain_vertexPullbackRelations (ι : ∀ i, W i ↪ V i)
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (X : Finset I) :
    (lowerDomain (vertexPullbackRelations ι R) X).card =
      (lowerDomain R X ∩ vertexBox ι X).card := by
  rw [lowerDomain_vertexPullbackRelations, card_vertexPullbackRelations]

/-- Coherence of actual relations is preserved by vertex restriction. -/
theorem coherent_vertexPullbackRelations (ι : ∀ i, W i ↪ V i)
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (hR : ∀ X, R X ⊆ lowerDomain R X) :
    ∀ X, vertexPullbackRelations ι R X ⊆ lowerDomain (vertexPullbackRelations ι R) X := by
  intro X x hx
  exact (mem_lowerDomain_vertexPullbackRelations ι R X x).mpr
    (hR X ((mem_vertexPullbackRelations ι R X x).mp hx))

variable [Fintype I]

/-- Actual global satisfying assignments pull back along the same vertex maps. -/
@[simp] theorem mem_globalDomain_vertexPullbackRelations (ι : ∀ i, W i ↪ V i)
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (H : Finset (Finset I))
    (x : ∀ i, W i) :
    x ∈ globalDomain (vertexPullbackRelations ι R) H ↔
      (fun i => ι i (x i)) ∈ globalDomain R H := by
  simp only [mem_globalDomain, mem_vertexPullbackRelations,
    mapEmbedding_apply, mapVertices_globalRestrict]

end PartiteComplex
end SingletonTransfer.Regularity
