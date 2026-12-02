module

public import SingletonTransfer.Regularity.VertexClassTests
public import SingletonTransfer.Regularity.RegularitySlicing

/-!
# Relative regularity on actual vertex subclasses

The size of the new actual boundary controls the slicing loss. Coordinate
injections carry every new face test to an old one, so the density and test
count stay unchanged and the error grows by the reciprocal volume ratio.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w

attribute [local instance] Classical.propDecidable

/-- An injection identifies the actual density of a preimage relation with
the density tested on the corresponding image. -/
theorem relativeDensity_preimage_embedding {A : Type u} {B : Type v}
    [DecidableEq A] [DecidableEq B] [Fintype B]
    (f : B ↪ A) (E : Finset A) (S : Finset B) :
    relativeDensity (Finset.univ.filter fun x => f x ∈ E) S =
      relativeDensity E (S.image f) := by
  have hinter : ((Finset.univ.filter fun x => f x ∈ E) ∩ S).image f =
      E ∩ S.image f := by
    ext a
    simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨hx, hS⟩, rfl⟩
      exact ⟨hx, x, hS, rfl⟩
    · rintro ⟨ha, x, hx, rfl⟩
      exact ⟨x, ⟨ha, hx⟩, rfl⟩
  rw [relativeDensity, relativeDensity, ← hinter,
    Finset.card_image_of_injective _ f.injective,
    Finset.card_image_of_injective _ f.injective]

/-- An actual injection transports regularity with separate threshold and
error budgets; the image tests and image ambient are checked explicitly. -/
theorem RegularOn.preimage_embedding_restrict {A : Type u} {B : Type v}
    [DecidableEq A] [DecidableEq B] [Fintype B]
    {E Ω : Finset A} {Ω' : Finset B}
    {test : Finset A → Prop} {test' : Finset B → Prop} {d δ ε : ℝ}
    (h : RegularOn E Ω test d δ) (f : B ↪ A)
    (htest : ∀ S, test' S → test (S.image f)) (hsub : Ω'.image f ⊆ Ω)
    (hδε : δ ≤ ε) (hscale : δ * (Ω.card : ℝ) ≤ ε * Ω'.card) :
    RegularOn (Finset.univ.filter fun x => f x ∈ E) Ω' test' d ε := by
  intro S hS hSΩ hlarge
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injective _ f.injective
  have hlarge' : δ * (Ω.card : ℝ) ≤ (S.image f).card := by
    rw [hcard]
    exact hscale.trans hlarge
  have ht := h (S.image f) (htest S hS) ((Finset.image_subset_image hSΩ).trans hsub) hlarge'
  rw [← relativeDensity_preimage_embedding f E S] at ht
  exact ht.trans hδε

/-- A new actual ambient of relative volume at least `α` costs exactly
the standard factor `1/α` in the regularity parameter. -/
theorem RegularOn.preimage_embedding_slice {A : Type u} {B : Type v}
    [DecidableEq A] [DecidableEq B] [Fintype B]
    {E Ω : Finset A} {Ω' : Finset B}
    {test : Finset A → Prop} {test' : Finset B → Prop} {d δ α : ℝ}
    (h : RegularOn E Ω test d δ) (f : B ↪ A)
    (htest : ∀ S, test' S → test (S.image f)) (hsub : Ω'.image f ⊆ Ω)
    (hδ : 0 ≤ δ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hsize : α * (Ω.card : ℝ) ≤ Ω'.card) :
    RegularOn (Finset.univ.filter fun x => f x ∈ E) Ω' test' d (δ / α) := by
  have hδε : δ ≤ δ / α := (le_div_iff₀ hα).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hα1 hδ)
  have hscale := mul_le_mul_of_nonneg_left hsize (div_nonneg hδ hα.le)
  rw [← mul_assoc, div_mul_cancel₀ _ hα.ne'] at hscale
  exact h.preimage_embedding_restrict f htest hsub hδε hscale

/-- When the new ambient is an admissible test, recentering at its actual
density has the usual sharp maximum of the threshold and density losses. -/
theorem RegularOn.preimage_embedding_slice_at_density {A : Type u} {B : Type v}
    [DecidableEq A] [DecidableEq B] [Fintype B]
    {E Ω : Finset A} {Ω' : Finset B}
    {test : Finset A → Prop} {test' : Finset B → Prop} {d δ α : ℝ}
    (h : RegularOn E Ω test d δ) (f : B ↪ A)
    (htest : ∀ S, test' S → test (S.image f)) (hsub : Ω'.image f ⊆ Ω)
    (hδ : 0 ≤ δ) (hα : 0 < α)
    (hsize : α * (Ω.card : ℝ) ≤ Ω'.card) (hΩ : test' Ω') (hδα : δ ≤ α) :
    RegularOn (Finset.univ.filter fun x => f x ∈ E) Ω' test'
      (relativeDensity (Finset.univ.filter fun x => f x ∈ E) Ω')
      (max (δ / α) (2 * δ)) := by
  have hcard : (Ω'.image f).card = Ω'.card := Finset.card_image_of_injective _ f.injective
  have hs := h.slice_at_density_max hsub hδ hα (by rwa [hcard]) (htest Ω' hΩ) hδα
  have ht := hs.preimage_embedding_restrict f htest (Finset.Subset.refl _)
    (le_refl _) (by rw [hcard])
  rwa [relativeDensity_preimage_embedding f E Ω']

namespace PartiteComplex

open LocalVertices FacePartition

variable {I : Type u} [LinearOrder I] [DecidableEq I]
  {V : I → Type v} {W : I → Type w}
  [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] {k q : ℕ} {d δ α : ℝ}

/-- Regularity passes to actual vertex subclasses with an explicit new
lower-boundary volume budget, preserving the prescribed density and `q`. -/
theorem regularOn_vertexPullbackRelations_face (ι : ∀ i, W i ↪ V i)
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (e : Face k I) (hk : 2 ≤ k)
    (hreg : RegularOn (R e.val) (lowerDomain R e.val) (FaceTest q e) d δ)
    (hδ : 0 ≤ δ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hsize : α * ((lowerDomain R e.val).card : ℝ) ≤
      (lowerDomain (vertexPullbackRelations ι R) e.val).card) :
    RegularOn (vertexPullbackRelations ι R e.val)
      (lowerDomain (vertexPullbackRelations ι R) e.val) (FaceTest q e) d (δ / α) := by
  apply hreg.preimage_embedding_slice (mapEmbedding ι e.val)
    (fun S hS => hS.image_mapEmbedding ι hk e) ?_ hδ hα hα1 hsize
  rw [image_lowerDomain_vertexPullbackRelations]
  exact Finset.inter_subset_left

/-- Cardinality-indexed form of regularity on an actual restricted face. -/
theorem regularOn_vertexPullbackRelations (ι : ∀ i, W i ↪ V i)
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (X : Finset I) (hX : 2 ≤ X.card)
    (hreg : RegularOn (R X) (lowerDomain R X)
      (FaceTest q (⟨X, rfl⟩ : Face X.card I)) d δ)
    (hδ : 0 ≤ δ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hsize : α * ((lowerDomain R X).card : ℝ) ≤
      (lowerDomain (vertexPullbackRelations ι R) X).card) :
    RegularOn (vertexPullbackRelations ι R X)
      (lowerDomain (vertexPullbackRelations ι R) X)
      (FaceTest q (⟨X, rfl⟩ : Face X.card I)) d (δ / α) :=
  regularOn_vertexPullbackRelations_face ι R ⟨X, rfl⟩ hX hreg hδ hα hα1 hsize

/-- The corresponding conclusion centered at the actual restricted density. -/
theorem regularOn_vertexPullbackRelations_at_density (ι : ∀ i, W i ↪ V i)
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (e : Face k I) (hk : 2 ≤ k)
    (hreg : RegularOn (R e.val) (lowerDomain R e.val) (FaceTest q e) d δ)
    (hδ : 0 ≤ δ) (hα : 0 < α)
    (hsize : α * ((lowerDomain R e.val).card : ℝ) ≤
      (lowerDomain (vertexPullbackRelations ι R) e.val).card)
    (hΩ : FaceTest q e (lowerDomain (vertexPullbackRelations ι R) e.val)) (hδα : δ ≤ α) :
    RegularOn (vertexPullbackRelations ι R e.val)
      (lowerDomain (vertexPullbackRelations ι R) e.val) (FaceTest q e)
      (relativeDensity (vertexPullbackRelations ι R e.val)
        (lowerDomain (vertexPullbackRelations ι R) e.val))
      (max (δ / α) (2 * δ)) := by
  apply hreg.preimage_embedding_slice_at_density (mapEmbedding ι e.val)
    (fun S hS => hS.image_mapEmbedding ι hk e) ?_ hδ hα hsize hΩ hδα
  rw [image_lowerDomain_vertexPullbackRelations]
  exact Finset.inter_subset_left

end PartiteComplex
end SingletonTransfer.Regularity
