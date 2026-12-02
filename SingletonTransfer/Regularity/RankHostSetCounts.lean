module

public import SingletonTransfer.Regularity.RankHostCapturedSets

/-! # Counting any original-host set through actual retained classes -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open Finset VertexRefinement
open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {Host : Type v} [Fintype Host] [DecidableEq Host]

def classIntersectionCount (S : RankHostGeometry.{u, v} r Host)
    (A : Finset Host) (i : S.Index) : ℕ :=
  (univ.filter fun x : S.Vertex i => S.embedding ⟨i, x⟩ ∈ A).card

omit [Fintype Host] in
theorem classIntersectionCount_le (S : RankHostGeometry.{u, v} r Host)
    (A : Finset Host) (i : S.Index) : S.classIntersectionCount A i ≤ S.order := by
  exact (card_le_univ _).trans_eq (S.class_card i)

theorem card_le_discard_add_class_counts (S : RankHostGeometry.{u, v} r Host)
    (A : Finset Host) :
    A.card ≤ (embeddingDiscard S.embedding).card + ∑ i, S.classIntersectionCount A i := by
  let R : Finset (Sigma S.Vertex) := univ.filter fun x => S.embedding x ∈ A
  have hsub : A ⊆ embeddingDiscard S.embedding ∪ R.image S.embedding := by
    intro z hz
    by_cases hd : z ∈ embeddingDiscard S.embedding
    · exact mem_union_left _ hd
    · have hex : ∃ x, S.embedding x = z := by
        simpa only [mem_embeddingDiscard, not_not] using hd
      obtain ⟨x, rfl⟩ := hex
      exact mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩)
  have hR : (R.image S.embedding).card = ∑ i, S.classIntersectionCount A i := by
    rw [card_image_of_injective _ S.embedding.injective]
    simp only [R, classIntersectionCount, card_filter, Fintype.sum_sigma]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans_eq (by rw [hR]))

theorem card_le_discard_add_prefix_and_cofaces (S : RankHostGeometry.{u, v} r Host)
    (A : Finset Host) (X : Finset S.Index) :
    A.card ≤ (embeddingDiscard S.embedding).card + X.card * S.order +
      ∑ i ∈ univ \ X, S.classIntersectionCount A i := by
  have hsmall : ∑ i ∈ X, S.classIntersectionCount A i ≤ X.card * S.order := by
    calc
      _ ≤ ∑ _i ∈ X, S.order := sum_le_sum (fun i _ => S.classIntersectionCount_le A i)
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  have hsplit : (∑ i, S.classIntersectionCount A i) =
      (∑ i ∈ X, S.classIntersectionCount A i) +
        ∑ i ∈ univ \ X, S.classIntersectionCount A i := by
    simpa only [add_comm] using (sum_sdiff (subset_univ X)
      (f := fun i => S.classIntersectionCount A i)).symm
  have h := S.card_le_discard_add_class_counts A
  rw [hsplit] at h
  omega

end SingletonTransfer.Regularity.RankHostGeometry
