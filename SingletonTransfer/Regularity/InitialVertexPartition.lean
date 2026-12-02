module

public import SingletonTransfer.Regularity.LabelChunks

/-!
# An actual initial vertex partition outside a pinned core

The old label classes outside the core are cut into full blocks. The core and
all incomplete blocks form one exceptional set. The blocks are indexed by a
finite ordinal, and their disjoint union embeds into the original vertex set.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

/-- Equal-sized, monochromatic actual blocks, with the pinned core exceptional. -/
structure InitialVertexPartition {X : Type u} {C : Type v}
    [Fintype X] [Fintype C] [DecidableEq X]
    (S : Finset X) (f : X → C) (h : ℕ) where
  count : ℕ
  block : Fin count → Finset X
  colour : Fin count → C
  exceptional : Finset X
  size_pos : 0 < h
  block_card : ∀ i, (block i).card = h
  block_colour : ∀ i x, x ∈ block i → f x = colour i
  disjoint : ∀ i j, i ≠ j → Disjoint (block i) (block j)
  disjoint_exceptional : ∀ i, Disjoint (block i) exceptional
  cover : (Finset.univ.biUnion block) ∪ exceptional = Finset.univ
  core_subset : S ⊆ exceptional
  exceptional_bound : exceptional.card ≤ S.card + Fintype.card C * (h - 1)

/-- The existing label-chunk construction applied to the complement of the core. -/
theorem nonempty_initialVertexPartition {X : Type u} {C : Type v}
    [Fintype X] [Fintype C] [DecidableEq X]
    (S : Finset X) (f : X → C) {h : ℕ} (hh : 0 < h) :
    Nonempty (InitialVertexPartition S f h) := by
  classical
  let Y := {x : X // x ∉ S}
  let : DecidableEq Y := Classical.decEq Y
  let g : Y → C := fun x => f x.val
  obtain ⟨A, R, hA, hdisj, hAR, hcover, hR, _⟩ := exists_label_chunks g hh
  let J := Σ c : C, Fin ((labelCell g c).card / h)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let block (i : Fin (Fintype.card J)) : Finset X := (A (e i)).image Subtype.val
  let exceptional : Finset X := S ∪ R.image Subtype.val
  have hblock (i : Fin (Fintype.card J)) (x : X) :
      x ∈ block i ↔ ∃ y : Y, y ∈ A (e i) ∧ y.val = x := by
    exact Finset.mem_image
  refine ⟨{
    count := Fintype.card J
    block := block
    colour := fun i => (e i).1
    exceptional := exceptional
    size_pos := hh
    block_card := ?_
    block_colour := ?_
    disjoint := ?_
    disjoint_exceptional := ?_
    cover := ?_
    core_subset := Finset.subset_union_left
    exceptional_bound := ?_ }⟩
  · intro i
    change ((A (e i)).image Subtype.val).card = h
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact (hA (e i)).1
  · intro i x hx
    obtain ⟨y, hy, rfl⟩ := (hblock i x).mp hx
    exact (mem_labelCell g (e i).1 y).mp ((hA (e i)).2 hy)
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨y, hy, rfl⟩ := (hblock i x).mp hxi
    obtain ⟨z, hz, hzy⟩ := (hblock j y.val).mp hxj
    have hzy' : z = y := Subtype.ext hzy
    subst z
    exact Finset.disjoint_left.mp (hdisj (e i) (e j)
      (fun heq => hij (e.injective heq))) hy hz
  · intro i
    apply Finset.disjoint_left.mpr
    intro x hxi hxR
    obtain ⟨y, hy, rfl⟩ := (hblock i x).mp hxi
    obtain hys | hyr := Finset.mem_union.mp hxR
    · exact y.property hys
    · obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hyr
      have hzy' : z = y := Subtype.ext hzy
      subst z
      exact Finset.disjoint_left.mp (hAR (e i)) hy hz
  · apply Finset.Subset.antisymm (Finset.subset_univ _)
    intro x _
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hxS)
    · let y : Y := ⟨x, hxS⟩
      have hy : y ∈ (Finset.univ.biUnion A) ∪ R := by
        exact Eq.mpr (congrArg (fun T => y ∈ T) hcover) (Finset.mem_univ y)
      obtain hyA | hyR := Finset.mem_union.mp hy
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hyA
        apply Finset.mem_union_left
        apply Finset.mem_biUnion.mpr
        refine ⟨e.symm j, Finset.mem_univ _, ?_⟩
        exact (hblock (e.symm j) x).mpr ⟨y, by simpa using hj, rfl⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨y, hyR, rfl⟩))
  · calc
      exceptional.card ≤ S.card + (R.image Subtype.val).card := Finset.card_union_le _ _
      _ = S.card + R.card := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective]
      _ ≤ S.card + Fintype.card C * (h - 1) := Nat.add_le_add_left hR _

namespace InitialVertexPartition

variable {X : Type u} {C : Type v} [Fintype X] [Fintype C] [DecidableEq X]
    {S : Finset X} {f : X → C} {h : ℕ}

/-- The actual vertices retained by the initial partition. -/
def retained (P : InitialVertexPartition S f h) : Finset X :=
  Finset.univ.biUnion P.block

theorem retained_disjoint_exceptional (P : InitialVertexPartition S f h) :
    Disjoint P.retained P.exceptional := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  exact Finset.disjoint_left.mp (P.disjoint_exceptional i) hi hy

theorem retained_card (P : InitialVertexPartition S f h) :
    P.retained.card = P.count * h := by
  rw [retained, Finset.card_biUnion]
  · simp only [P.block_card, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  · intro i _ j _ hij
    exact P.disjoint i j hij

/-- No vertices are lost from the accounting: only their exceptional status changes. -/
theorem count_mul_size_add_exceptional (P : InitialVertexPartition S f h) :
    P.count * h + P.exceptional.card = Fintype.card X := by
  have hc := congrArg Finset.card P.cover
  change (P.retained ∪ P.exceptional).card = Finset.univ.card at hc
  rw [Finset.card_union_of_disjoint P.retained_disjoint_exceptional,
    Finset.card_univ] at hc
  simpa only [← P.retained_card] using hc

theorem block_disjoint_core (P : InitialVertexPartition S f h) (i : Fin P.count) :
    Disjoint (P.block i) S :=
  (P.disjoint_exceptional i).mono_right P.core_subset

/-- Each retained block is an actual finite vertex class. -/
abbrev VertexClass (P : InitialVertexPartition S f h) (i : Fin P.count) :=
  ↥(P.block i)

theorem card_vertexClass (P : InitialVertexPartition S f h) (i : Fin P.count) :
    Fintype.card (P.VertexClass i) = h := by
  simpa only [Fintype.card_coe] using P.block_card i

/-- Distinct block coordinates represent distinct original host vertices. -/
def vertexEmbedding (P : InitialVertexPartition S f h) :
    (Σ i : Fin P.count, P.VertexClass i) ↪ X where
  toFun x := x.2.val
  inj' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    change x.val = y.val at hxy
    have hij : i = j := by
      by_contra hij
      exact Finset.disjoint_left.mp (P.disjoint i j hij) x.property
        (hxy.symm ▸ y.property)
    subst j
    congr 1
    exact Subtype.ext hxy

@[simp] theorem vertexEmbedding_apply (P : InitialVertexPartition S f h)
    (i : Fin P.count) (x : P.VertexClass i) :
    P.vertexEmbedding ⟨i, x⟩ = x.val := rfl

theorem image_vertexEmbedding (P : InitialVertexPartition S f h) :
    Finset.univ.image P.vertexEmbedding = P.retained := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, retained,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨i, y⟩, rfl⟩
    exact ⟨i, y.property⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩

theorem vertexEmbedding_colour (P : InitialVertexPartition S f h)
    (i : Fin P.count) (x : P.VertexClass i) :
    f (P.vertexEmbedding ⟨i, x⟩) = P.colour i :=
  P.block_colour i x.val x.property

end InitialVertexPartition

end SingletonTransfer.Regularity
