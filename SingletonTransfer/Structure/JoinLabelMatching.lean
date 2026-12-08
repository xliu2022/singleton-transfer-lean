module

public import SingletonTransfer.Structure.JoinPartitionEdit
public import Mathlib.Logic.Equiv.Fintype

/-!
# Matching finite partitions with differing part sizes

In each class keep the smaller of the two class sizes, pair these kept
vertices, and extend the partial bijection to a permutation.  The number
of remaining label mismatches is at most the sum of the class surpluses.
Every source class that fits completely in its target is preserved in full.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v
variable {V : Type u} {I : Type v} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def labelFiber (l : V → I) (i : I) : Finset V := Finset.univ.filter (fun x => l x = i)

omit [DecidableEq V] [Fintype I] in
@[simp] theorem mem_labelFiber (l : V → I) (i : I) (x : V) :
    x ∈ labelFiber l i ↔ l x = i := by simp [labelFiber]

omit [DecidableEq V] in
theorem sum_card_labelFiber (l : V → I) : ∑ i, (labelFiber l i).card = Fintype.card V := by
  simp only [labelFiber, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

def fiberSegmentEmbedding (l : V → I) (s : I → ℕ)
    (hs : ∀ i, s i ≤ (labelFiber l i).card) (i : I) : Fin (s i) ↪ labelFiber l i :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin, Fintype.card_coe] using hs i))

def partialFiberEmbedding (l : V → I) (s : I → ℕ)
    (hs : ∀ i, s i ≤ (labelFiber l i).card) : (Σ i, Fin (s i)) ↪ V where
  toFun x := (fiberSegmentEmbedding l s hs x.1 x.2).val
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    have ha := (mem_labelFiber l i _).mp (fiberSegmentEmbedding l s hs i a).property
    have hb := (mem_labelFiber l j _).mp (fiberSegmentEmbedding l s hs j b).property
    have hij : i = j := ha.symm.trans ((congrArg l hab).trans hb)
    subst j
    have he : a = b := (fiberSegmentEmbedding l s hs i).injective (Subtype.ext hab)
    subst b
    rfl

omit [DecidableEq V] [Fintype I] in
theorem partialFiberEmbedding_label (l : V → I) (s : I → ℕ)
    (hs : ∀ i, s i ≤ (labelFiber l i).card) (x : Σ i, Fin (s i)) :
    l (partialFiberEmbedding l s hs x) = x.1 :=
  (mem_labelFiber l x.1 _).mp (fiberSegmentEmbedding l s hs x.1 x.2).property

omit [Fintype I] in
theorem partialFiberEmbedding_covers (l : V → I) (s : I → ℕ)
    (hs : ∀ i, s i ≤ (labelFiber l i).card) (i : I)
    (he : s i = (labelFiber l i).card) (x : V) (hx : l x = i) :
    ∃ j : Fin (s i), partialFiberEmbedding l s hs ⟨i, j⟩ = x := by
  have hsurj : Function.Surjective (fiberSegmentEmbedding l s hs i) := by
    by_contra hnot
    have hlt := Fintype.card_lt_of_injective_not_surjective _
      (fiberSegmentEmbedding l s hs i).injective hnot
    simp only [Fintype.card_fin, Fintype.card_coe, he, lt_self_iff_false] at hlt
  obtain ⟨j, hj⟩ := hsurj ⟨x, (mem_labelFiber l i x).mpr hx⟩
  exact ⟨j, congrArg Subtype.val hj⟩

/-- A finite partition can be matched to another while discarding no more
vertices than its total surplus.  Classes with no surplus match completely. -/
theorem exists_perm_match_labels (l l' : V → I) :
    ∃ e : Equiv.Perm V,
      (∀ x, (labelFiber l (l x)).card ≤ (labelFiber l' (l x)).card → l' (e x) = l x) ∧
      (Finset.univ.filter (fun x => l x ≠ l' (e x))).card ≤
        ∑ i, ((labelFiber l i).card - (labelFiber l' i).card) := by
  let s : I → ℕ := fun i => min (labelFiber l i).card (labelFiber l' i).card
  let hp : ∀ i, s i ≤ (labelFiber l i).card := fun i => min_le_left _ _
  let hq : ∀ i, s i ≤ (labelFiber l' i).card := fun i => min_le_right _ _
  let p := partialFiberEmbedding l s hp
  let r := partialFiberEmbedding l' s hq
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair p r p.injective r.injective
  have hmatch (x : Σ i, Fin (s i)) : l' (e (p x)) = l (p x) := by
    rw [he]
    exact (partialFiberEmbedding_label l' s hq x).trans
      (partialFiberEmbedding_label l s hp x).symm
  refine ⟨e, ?_, ?_⟩
  · intro x hx
    have hs : s (l x) = (labelFiber l (l x)).card := min_eq_left hx
    obtain ⟨j, hj⟩ := partialFiberEmbedding_covers l s hp (l x) hs x rfl
    change p ⟨l x, j⟩ = x at hj
    simpa only [hj] using hmatch ⟨l x, j⟩
  · let A := Finset.univ.filter (fun x => l x ≠ l' (e x))
    have hsub : A ⊆ Finset.univ \ Finset.univ.image p := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro himage
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himage
      exact (Finset.mem_filter.mp hx).2 (hmatch y).symm
    have hc : A.card ≤ Fintype.card V - ∑ i, s i := by
      have h := Finset.card_le_card hsub
      simpa only [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_image_of_injective _ p.injective, Fintype.card_sigma, Fintype.card_fin] using h
    have hsum : Fintype.card V ≤ ∑ i, s i +
        ∑ i, ((labelFiber l i).card - (labelFiber l' i).card) := by
      rw [← sum_card_labelFiber l, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      dsimp only [s]
      omega
    change A.card ≤ _
    omega

end SingletonTransfer.KGraph
