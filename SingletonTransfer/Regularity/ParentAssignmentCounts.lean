module

public import SingletonTransfer.Regularity.ParentFaceAssignments
public import SingletonTransfer.Regularity.ParentCollisionMass
public import SingletonTransfer.Regularity.TypeMapTests

/-!
# Actual assignment counts under joint vertex refinement

Assignments in different child faces can have the same parent face. Their
actual vertex sets are nevertheless disjointly represented when the full
child vertex union embeds into the old vertex union. Thus a sum of inherited
error counts pays each old assignment at most once, independently of the
number of child faces above an old face.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

namespace LocalVertices

variable {I : Type u} {J : Type v} [DecidableEq I]
  {V : I → Type w} {W : J → Type z}

/-- The local parent embedding and the joint vertex map represent exactly
the same actual unordered vertices. -/
theorem toEdge_parentEmbedding (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) (x : LocalVertices W X) :
    toEdge (parentEmbedding τ ι X hX x) =
      (toEdge x).image (VertexRefinement.vertexMap τ ι) := by
  apply Finset.Subset.antisymm
  · rintro ⟨i, v⟩ hv
    obtain ⟨hi, hv⟩ := (mem_toEdge _ i v).mp hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    refine Finset.mem_image.mpr ⟨⟨j, x ⟨j, hj⟩⟩, mem_toEdge_self x ⟨j, hj⟩, ?_⟩
    change (⟨τ j, ι j (x ⟨j, hj⟩)⟩ : Sigma V) = ⟨τ j, v⟩
    apply congrArg (Sigma.mk (τ j))
    exact (parentEmbedding_apply_parent τ ι X hX x ⟨j, hj⟩).symm.trans hv
  · intro v hv
    obtain ⟨⟨j, y⟩, hy, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hj, rfl⟩ := (mem_toEdge x j y).mp hy
    exact (mem_toEdge _ (τ j) (ι j (x ⟨j, hj⟩))).mpr
      ⟨Finset.mem_image.mpr ⟨j, hj, rfl⟩,
        parentEmbedding_apply_parent τ ι X hX x ⟨j, hj⟩⟩

end LocalVertices

namespace VertexRefinement

variable {I : Type u} {J : Type v} [Fintype I] [Fintype J] [DecidableEq I]
  {V : I → Type w} {W : J → Type z}
  [∀ i, Fintype (V i)] [∀ j, Fintype (W j)] {k : ℕ}

/-- A family of child assignments inherited on parent-crossing faces maps
to a subset of the genuine old relation graph. -/
theorem image_partiteGraph_subset_of_parentEmbedding
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (S : ∀ X : Face k J, Finset (LocalVertices W X.val))
    (R : ∀ Y : Face k I, Finset (LocalVertices V Y.val))
    (hmap : ∀ X x, x ∈ S X → ∃ hX : ParentCrossing τ X.val,
      LocalVertices.parentEmbedding τ ι X.val hX x ∈
        R (FacePartition.imageFace τ X hX)) :
    (partiteGraph S).edges.image (Finset.image (vertexMap τ ι)) ⊆
      (partiteGraph R).edges := by
  intro E hE
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨X, x, hx, rfl⟩ := (mem_partiteGraph S F).mp hF
  obtain ⟨hX, hR⟩ := hmap X x hx
  rw [← LocalVertices.toEdge_parentEmbedding τ ι X.val hX x]
  exact (toEdge_mem_partiteGraph R (FacePartition.imageFace τ X hX) _).mpr hR

/-- Joint injectivity counts each actual old assignment at most once,
even when many different child faces have the same parent image face. -/
theorem sum_card_le_of_parentEmbedding
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι))
    (S : ∀ X : Face k J, Finset (LocalVertices W X.val))
    (R : ∀ Y : Face k I, Finset (LocalVertices V Y.val))
    (hmap : ∀ X x, x ∈ S X → ∃ hX : ParentCrossing τ X.val,
      LocalVertices.parentEmbedding τ ι X.val hX x ∈
        R (FacePartition.imageFace τ X hX)) :
    (∑ X, (S X).card) ≤ ∑ Y, (R Y).card := by
  rw [← card_partiteGraph_eq_sum S, ← card_partiteGraph_eq_sum R]
  calc
    _ = ((partiteGraph S).edges.image (Finset.image (vertexMap τ ι))).card :=
      (Finset.card_image_of_injective _ (Finset.image_injective hι)).symm
    _ ≤ _ := Finset.card_le_card
      (image_partiteGraph_subset_of_parentEmbedding τ ι S R hmap)

end VertexRefinement

end SingletonTransfer.Regularity
