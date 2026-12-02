module

public import SingletonTransfer.Regularity.ParentProfileTransport
public import SingletonTransfer.Regularity.TypeMapTests
public import SingletonTransfer.Regularity.VertexClassRegularity

/-!
# Regularity on the crossing faces of an actual child hierarchy

Child face tests first embed into the product of their parent vertex
classes and then pass through the locally injective type map. The number
of tests and the reciprocal target density are unchanged. The slicing
loss is exactly the reciprocal of the supplied actual boundary-volume
ratio. Only parent-crossing faces are asserted regular; collision faces
are left for the separate hierarchy completion construction.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w z

attribute [local instance] Classical.propDecidable

namespace FacePartition

open LocalVertices

variable {I : Type u} {J : Type v} [LinearOrder I] [LinearOrder J]
  [DecidableEq I] [DecidableEq J] {V : I → Type w} {W : J → Type z}
  [∀ i, Fintype (V i)] [∀ j, Fintype (W j)] {k q : ℕ}

/-- Actual parent embeddings carry child face tests to old face tests with
exactly the same number of constituent tests. -/
theorem FaceTest.image_parentEmbedding (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hk : 2 ≤ k) (e : Face k J) (hX : Set.InjOn τ (↑e.val : Set J))
    {B : Finset (LocalVertices W e.val)} (hB : FaceTest q e B) :
    FaceTest q (imageFace τ e hX) (B.image (parentEmbedding τ ι e.val hX)) := by
  have h₁ := hB.image_mapEmbedding ι hk e
  have h₂ := h₁.image_pullEquiv_symm (by omega) τ e hX
  simpa only [Finset.image_image, parentEmbedding, VertexRefinement.assignmentEmbedding,
    Function.Embedding.coe_trans, Equiv.toEmbedding, Function.Embedding.coeFn_mk] using h₂

end FacePartition

namespace ComplexPartition

open PartiteComplex LocalVertices FacePartition

variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]
  [LinearOrder I] [LinearOrder J] {V : I → Type w} {W : J → Type z}
  [∀ i, Fintype (V i)] [∀ j, Fintype (W j)] {s k q : ℕ} {a : ℕ → ℕ}

local instance parentHierarchyRegularityDecEqI : DecidableEq I := Classical.decEq _
local instance parentHierarchyRegularityDecEqJ : DecidableEq J := Classical.decEq _

/-- A single crossing face retains its actual parent regularity after the
explicit boundary-volume slicing loss, for every child profile. -/
theorem regularOn_parentPullback_crossing_face
    (P : Labeling V s a) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (d p : Profile J s a) (p₀ : Profile I s a)
    (e : Face k J) (hX : Set.InjOn τ (↑e.val : Set J)) (hk : 2 ≤ k)
    {density δ α : ℝ}
    (hreg : RegularOn
      (relation P (profileOnParent τ e.val hX p p₀) (e.val.image τ))
      (lowerDomain (relation P (profileOnParent τ e.val hX p p₀)) (e.val.image τ))
      (FaceTest q (imageFace τ e hX)) density δ)
    (hδ : 0 ≤ δ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hvolume : α *
      ((lowerDomain (relation P (profileOnParent τ e.val hX p p₀)) (e.val.image τ)).card : ℝ) ≤
        (lowerDomain (relation (P.parentPullback τ ι d) p) e.val).card) :
    RegularOn (relation (P.parentPullback τ ι d) p e.val)
      (lowerDomain (relation (P.parentPullback τ ι d) p) e.val)
      (FaceTest q e) density (δ / α) := by
  have hsub :
      (lowerDomain (relation (P.parentPullback τ ι d) p) e.val).image
        (parentEmbedding τ ι e.val hX) ⊆
      lowerDomain (relation P (profileOnParent τ e.val hX p p₀)) (e.val.image τ) := by
    rw [lowerDomain_profileOnParent P τ ι d p p₀ e.val hX,
      image_lowerDomain_parentPullback P τ ι d (profileOnParent τ e.val hX p p₀) e.val hX]
    exact Finset.inter_subset_left
  have h := hreg.preimage_embedding_slice (parentEmbedding τ ι e.val hX)
    (fun (B : Finset (LocalVertices W e.val)) (hB : FaceTest q e B) =>
      FaceTest.image_parentEmbedding τ ι hk e hX hB) hsub hδ hα hα1 hvolume
  rw [← relation_parentPullback_arbitrary_profile P τ ι d p p₀ e.val hX] at h
  exact h

/-- A regular old hierarchy gives the required reciprocal-density
regularity on every parent-crossing face of the one actual child hierarchy.
No regularity or equitability is asserted on its collision faces. -/
theorem RegularCells.parentPullback_crossing {P : Labeling V s a}
    {qold : Finset I → ℕ} {δ : ℕ → ℝ} (hP : RegularCells P qold δ)
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (d : Profile J s a) (p₀ : Profile I s a) (α : ℕ → ℝ)
    (hδ : ∀ j, 2 ≤ j → j ≤ s → 0 ≤ δ j)
    (hα : ∀ j, 2 ≤ j → j ≤ s → 0 < α j)
    (hα1 : ∀ j, 2 ≤ j → j ≤ s → α j ≤ 1)
    (hvolume : ∀ (p : Profile J s a) (X : Finset J)
      (hX : Set.InjOn τ (↑X : Set J)), 2 ≤ X.card → X.card ≤ s →
      (lowerDomain (relation (P.parentPullback τ ι d) p) X).Nonempty →
      α X.card *
        ((lowerDomain (relation P (profileOnParent τ X hX p p₀)) (X.image τ)).card : ℝ) ≤
          (lowerDomain (relation (P.parentPullback τ ι d) p) X).card) :
    ∀ (p : Profile J s a) (X : Finset J), 2 ≤ X.card → X.card ≤ s →
      ∀ _hX : Set.InjOn τ (↑X : Set J),
        (lowerDomain (relation (P.parentPullback τ ι d) p) X).Nonempty →
        RegularOn (relation (P.parentPullback τ ι d) p X)
          (lowerDomain (relation (P.parentPullback τ ι d) p) X)
          (FaceTest (qold (X.image τ)) (⟨X, rfl⟩ : Face X.card J))
          ((a X.card : ℝ)⁻¹) (δ X.card / α X.card) := by
  intro p X hX2 hXs hX hΩ
  have hcard : (X.image τ).card = X.card := Finset.card_image_of_injOn hX
  have hΩold :
      (lowerDomain (relation P (profileOnParent τ X hX p p₀)) (X.image τ)).Nonempty := by
    obtain ⟨x, hx⟩ := hΩ
    rw [lowerDomain_parentPullback_arbitrary_profile P τ ι d p p₀ X hX,
      Finset.mem_filter] at hx
    exact ⟨parentEmbedding τ ι X hX x, hx.2⟩
  have hreg := (regularCells_iff_faceTest P qold δ).mp hP
    (profileOnParent τ X hX p p₀) (X.image τ) (by omega) (by omega) hΩold
  have hreg' : ∀ (l : ℕ) (hl : (X.image τ).card = l),
      RegularOn (relation P (profileOnParent τ X hX p p₀) (X.image τ))
        (lowerDomain (relation P (profileOnParent τ X hX p p₀)) (X.image τ))
        (FaceTest (qold (X.image τ)) (⟨X.image τ, hl⟩ : Face l I))
        ((a l : ℝ)⁻¹) (δ l) := by
    intro l hl
    subst l
    exact hreg
  exact regularOn_parentPullback_crossing_face P τ ι d p p₀ ⟨X, rfl⟩ hX hX2
    (hreg' X.card hcard) (hδ X.card hX2 hXs) (hα X.card hX2 hXs)
    (hα1 X.card hX2 hXs) (hvolume p X hX hX2 hXs hΩ)

end ComplexPartition
end SingletonTransfer.Regularity
