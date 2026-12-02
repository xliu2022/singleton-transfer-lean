module

public import SingletonTransfer.Regularity.ParentAssignmentCounts

/-!
# The unique child subface above a parent subface

Within a parent-crossing child face, every parent subface has an actual
child preimage of the same rank. Its vertex assignment represents exactly
the restriction of the same parent assignment, also after an arbitrary
outer embedding into the original host.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.LocalVertices

open VertexRefinement FacePartition

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {I : Type u} {J : Type v} [DecidableEq I]
  {V : I → Type w} {W : J → Type z} {r : ℕ}

/-- The actual child preimage of a parent subface inside one crossing face. -/
def parentSubface (τ : J → I) (X : Finset J) (hX : Set.InjOn τ (↑X : Set J))
    (D : Face r I) (hD : D.val ⊆ X.image τ) : Face r J :=
  ⟨preimageWithin τ X D.val, by
    have hsub := preimageWithin_subset τ X D.val
    rw [← Finset.card_image_of_injOn (hX.mono hsub), image_preimageWithin τ X hD]
    exact D.property⟩

theorem parentSubface_subset (τ : J → I) (X : Finset J)
    (hX : Set.InjOn τ (↑X : Set J)) (D : Face r I) (hD : D.val ⊆ X.image τ) :
    (parentSubface τ X hX D hD).val ⊆ X := preimageWithin_subset τ X D.val

/-- The selected child face has exactly the requested parent image. -/
theorem image_parentSubface (τ : J → I) (X : Finset J)
    (hX : Set.InjOn τ (↑X : Set J)) (D : Face r I) (hD : D.val ⊆ X.image τ) :
    (parentSubface τ X hX D hD).val.image τ = D.val :=
  image_preimageWithin τ X hD

/-- Parent restriction and child restriction represent the same actual
unordered vertex set. The parent map need only be injective on `X`. -/
theorem toEdge_restrict_parentSubface (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J))
    (D : Face r I) (hD : D.val ⊆ X.image τ) (x : LocalVertices W X) :
    toEdge (restrict hD (parentEmbedding τ ι X hX x)) =
      (toEdge (restrict (parentSubface_subset τ X hX D hD) x)).image (vertexMap τ ι) := by
  let Y := parentSubface τ X hX D hD
  have hY : Y.val ⊆ X := parentSubface_subset τ X hX D hD
  have himage : Y.val.image τ = D.val := image_parentSubface τ X hX D hD
  have hcongr (Z : Finset I) (hZ : Z ⊆ X.image τ) (hZD : Z = D.val) :
      toEdge (restrict hZ (parentEmbedding τ ι X hX x)) =
        toEdge (restrict hD (parentEmbedding τ ι X hX x)) := by
    subst Z
    rfl
  calc
    _ = toEdge (restrict (Finset.image_subset_image hY) (parentEmbedding τ ι X hX x)) :=
      (hcongr _ _ himage).symm
    _ = toEdge (parentEmbedding τ ι Y.val (hX.mono hY) (restrict hY x)) :=
      congrArg toEdge (restrict_parentEmbedding τ ι hY hX x)
    _ = _ := toEdge_parentEmbedding τ ι Y.val (hX.mono hY) (restrict hY x)

/-- The same parent/child restriction identity holds in any outer host. -/
theorem image_toEdge_restrict_parentSubface {Host : Type t} [DecidableEq Host]
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (oldι : Sigma V ↪ Host)
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J))
    (D : Face r I) (hD : D.val ⊆ X.image τ) (x : LocalVertices W X) :
    (toEdge (restrict hD (parentEmbedding τ ι X hX x))).image oldι =
      (toEdge (restrict (parentSubface_subset τ X hX D hD) x)).image
        ((vertexEmbedding τ ι hι).trans oldι) := by
  rw [toEdge_restrict_parentSubface, Finset.image_image]
  rfl

end SingletonTransfer.Regularity.LocalVertices
