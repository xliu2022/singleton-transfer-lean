module

public import SingletonTransfer.Regularity.ParentCrossingFaces

/-!
# Actual assignments under a possibly noninjective parent map

Distinct child classes may have the same parent. On a face whose parent
types are distinct, the coordinate embeddings nevertheless give an actual
embedding into the old image face. These embeddings commute with every
subface restriction and retain the images of the actual child coordinates.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.LocalVertices

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} {J : Type v} [DecidableEq I]
  {V : I → Type w} {W : J → Type z}

/-- Embed one crossing child face into its actual parent image face. -/
abbrev parentEmbedding (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) :
    LocalVertices W X ↪ LocalVertices V (X.image τ) :=
  VertexRefinement.assignmentEmbedding τ ι X hX

/-- Pulling the parent assignment back reads exactly the embedded child coordinates. -/
@[simp] theorem pull_parentEmbedding (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) (x : LocalVertices W X) :
    pull τ X (parentEmbedding τ ι X hX x) = mapEmbedding ι X x :=
  (pullEquiv τ X hX).apply_symm_apply _

/-- The value at the parent of a selected child is its actual embedded vertex. -/
theorem parentEmbedding_apply_parent (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) (x : LocalVertices W X) (j : X) :
    parentEmbedding τ ι X hX x
      ⟨τ j.val, Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩⟩ = ι j.val (x j) :=
  congrFun (pull_parentEmbedding τ ι X hX x) j

/-- Parent embeddings on all subfaces are restrictions of the same actual assignment. -/
theorem restrict_parentEmbedding (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    {X Y : Finset J} (hYX : Y ⊆ X) (hX : Set.InjOn τ (↑X : Set J))
    (x : LocalVertices W X) :
    restrict (Finset.image_subset_image hYX) (parentEmbedding τ ι X hX x) =
      parentEmbedding τ ι Y (hX.mono hYX) (restrict hYX x) := by
  apply pull_injective τ Y
  rw [← restrict_pull τ hYX, pull_parentEmbedding, pull_parentEmbedding]
  rfl

variable [∀ j, Fintype (W j)]

/-- The actual child box on the parent image face. -/
abbrev parentBox (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) :
    Finset (LocalVertices V (X.image τ)) :=
  VertexRefinement.assignmentBox τ ι X hX

@[simp] theorem mem_parentBox (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J))
    (x : LocalVertices V (X.image τ)) :
    x ∈ parentBox τ ι X hX ↔ ∃ y, parentEmbedding τ ι X hX y = x :=
  VertexRefinement.mem_assignmentBox τ ι X hX x

/-- Actual assignment cardinalities are unchanged by the parent embedding. -/
theorem card_parentBox (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) :
    (parentBox τ ι X hX).card = Fintype.card (LocalVertices W X) :=
  VertexRefinement.card_assignmentBox τ ι X hX

end SingletonTransfer.Regularity.LocalVertices
