module

public import SingletonTransfer.Regularity.OriginalHostColouredSourceStabilization

/-! # Actual captured subsets and pinned vertices of a retained class system -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open Finset VertexRefinement
open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {Host : Type v} [Fintype Host] [DecidableEq Host]

def classImage (S : RankHostGeometry.{u, v} r Host) (i : S.Index) : Finset Host :=
  univ.image fun x : S.Vertex i => S.embedding ⟨i, x⟩

omit [Fintype Host] in
@[simp] theorem mem_classImage (S : RankHostGeometry.{u, v} r Host)
    (i : S.Index) (z : Host) :
    z ∈ S.classImage i ↔ ∃ x : S.Vertex i, S.embedding ⟨i, x⟩ = z := by
  simp only [classImage, mem_image, mem_univ, true_and]

omit [Fintype Host] in
theorem classImage_card (S : RankHostGeometry.{u, v} r Host) (i : S.Index) :
    (S.classImage i).card = S.order := by
  rw [classImage, card_image_of_injective, card_univ, S.class_card]
  intro x y h
  exact eq_of_heq (Sigma.mk.inj_iff.mp (S.embedding.injective h)).2

omit [Fintype Host] in
theorem classImage_disjoint (S : RankHostGeometry.{u, v} r Host)
    {i j : S.Index} (hij : i ≠ j) : Disjoint (S.classImage i) (S.classImage j) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x, hx⟩ := (S.mem_classImage i z).mp hz
  obtain ⟨y, hy⟩ := (S.mem_classImage j z).mp hz'
  exact hij (congrArg Sigma.fst (S.embedding.injective (hx.trans hy.symm)))

def CapturesSet (S : RankHostGeometry.{u, v} r Host) (A : Finset Host) : Prop :=
  ∀ i (x y : S.Vertex i), S.embedding ⟨i, x⟩ ∈ A ↔ S.embedding ⟨i, y⟩ ∈ A

def capturedClasses (S : RankHostGeometry.{u, v} r Host) (A : Finset Host) : Finset S.Index :=
  univ.filter fun i => ∀ x : S.Vertex i, S.embedding ⟨i, x⟩ ∈ A

omit [Fintype Host] in
@[simp] theorem mem_capturedClasses (S : RankHostGeometry.{u, v} r Host)
    (A : Finset Host) (i : S.Index) :
    i ∈ S.capturedClasses A ↔ ∀ x : S.Vertex i, S.embedding ⟨i, x⟩ ∈ A := by
  simp only [capturedClasses, mem_filter, mem_univ, true_and]

theorem capturedClasses_union (S : RankHostGeometry.{u, v} r Host)
    (A : Finset Host) (hA : S.CapturesSet A) :
    (S.capturedClasses A).biUnion S.classImage = A \ embeddingDiscard S.embedding := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi, hz⟩ := mem_biUnion.mp hz
    obtain ⟨x, rfl⟩ := (S.mem_classImage i z).mp hz
    refine mem_sdiff.mpr ⟨(S.mem_capturedClasses A i).mp hi x, ?_⟩
    rw [mem_embeddingDiscard]
    exact fun h => h ⟨⟨i, x⟩, rfl⟩
  · intro hz
    obtain ⟨hzA, hzD⟩ := mem_sdiff.mp hz
    have hex : ∃ x, S.embedding x = z := by
      simpa only [mem_embeddingDiscard, not_not] using hzD
    obtain ⟨⟨i, x⟩, rfl⟩ := hex
    refine mem_biUnion.mpr ⟨i, (S.mem_capturedClasses A i).mpr ?_, ?_⟩
    · intro y
      exact (hA i x y).mp hzA
    · exact (S.mem_classImage i _).mpr ⟨x, rfl⟩

theorem capturedClasses_volume (S : RankHostGeometry.{u, v} r Host)
    (A : Finset Host) (hA : S.CapturesSet A) :
    (S.capturedClasses A).card * S.order = (A \ embeddingDiscard S.embedding).card := by
  rw [← S.capturedClasses_union A hA, card_biUnion]
  · simp only [S.classImage_card, sum_const, nsmul_eq_mul, Nat.cast_id]
  · intro i _ j _ hij
    exact S.classImage_disjoint hij

theorem capturedClasses_card_lower (S : RankHostGeometry.{u, v} r Host)
    (A : Finset Host) (hA : S.CapturesSet A) :
    A.card ≤ (S.capturedClasses A).card * S.order + (embeddingDiscard S.embedding).card := by
  rw [S.capturedClasses_volume A hA]
  have hsub : A ⊆ (A \ embeddingDiscard S.embedding) ∪ embeddingDiscard S.embedding := by
    intro x hx
    by_cases hd : x ∈ embeddingDiscard S.embedding
    · exact mem_union_right _ hd
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hd⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

theorem capturedClasses_density_lower (S : RankHostGeometry.{u, v} r Host)
    (A : Finset Host) (hA : S.CapturesSet A) {β ρ : ℝ}
    (hρ : S.DiscardBudget ρ) (hβρ : ρ ≤ β)
    (hsize : β * Fintype.card Host ≤ (A.card : ℝ)) :
    (β - ρ) * Fintype.card S.Index ≤ ((S.capturedClasses A).card : ℝ) := by
  have hcard : (A.card : ℝ) ≤
      ((S.capturedClasses A).card : ℝ) * S.order + (embeddingDiscard S.embedding).card := by
    exact_mod_cast S.capturedClasses_card_lower A hA
  have hret : (Fintype.card S.Index : ℝ) * S.order ≤ Fintype.card Host := by
    exact_mod_cast S.total_card ▸
      Fintype.card_le_of_injective S.embedding S.embedding.injective
  have hmul := mul_le_mul_of_nonneg_left hret (sub_nonneg.mpr hβρ)
  have hfin : (β - ρ) * ((Fintype.card S.Index : ℝ) * S.order) ≤
      ((S.capturedClasses A).card : ℝ) * S.order := by
    change ((embeddingDiscard S.embedding).card : ℝ) ≤ ρ * Fintype.card Host at hρ
    nlinarith
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr S.order_pos : (0 : ℝ) < S.order)).mp
  convert hfin using 1 <;> ring

omit [Fintype Host] in
theorem avoids_captured_small_set (S : RankHostGeometry.{u, v} r Host)
    (A : Finset Host) (hA : S.CapturesSet A) (hsmall : A.card < S.order) :
    ∀ i (x : S.Vertex i), S.embedding ⟨i, x⟩ ∉ A := by
  intro i x hx
  have hsub : S.classImage i ⊆ A := by
    intro z hz
    obtain ⟨y, rfl⟩ := (S.mem_classImage i z).mp hz
    exact (hA i x y).mp hx
  have hcard := card_le_card hsub
  rw [S.classImage_card] at hcard
  exact (Nat.not_le_of_lt hsmall) hcard

def membershipColour {J : Type w} [Fintype J] (A : J → Finset Host) (x : Host) : Finset J :=
  univ.filter fun j => x ∈ A j

omit [Fintype Host] in
theorem capturesSet_of_membershipColour (S : RankHostGeometry.{u, v} r Host)
    {J : Type w} [Fintype J] (A : J → Finset Host)
    (h : S.CapturesRoot (membershipColour A)) (j : J) : S.CapturesSet (A j) := by
  intro i x y
  have he := congrArg (fun z => j ∈ z) (h i x y)
  simpa only [membershipColour, mem_filter, mem_univ, true_and] using Iff.of_eq he

end SingletonTransfer.Regularity.RankHostGeometry
