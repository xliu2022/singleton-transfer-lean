module

public import SingletonTransfer.Regularity.EquitableChunks

/-!
# Equal-size chunks refining old labels

Full chunks retain their old label. All leftover points form one actual
remainder set, with fewer than `h` points from each old fibre.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

/-- Every actual old label partition has disjoint full chunks and a small remainder. -/
theorem exists_label_chunks {X : Type u} {C : Type v} [Fintype X] [Fintype C]
    (f : X → C) {h : ℕ} (hh : 0 < h) :
    ∃ (A : (Σ c, Fin ((labelCell f c).card / h)) → Finset X) (R : Finset X),
      (∀ i, (A i).card = h ∧ A i ⊆ labelCell f i.1) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, Disjoint (A i) R) ∧
      (Finset.univ.biUnion A) ∪ R = Finset.univ ∧
      R.card ≤ Fintype.card C * (h - 1) ∧
      (∀ c, (R ∩ labelCell f c).card = (labelCell f c).card % h) := by
  classical
  let P (c : C) : EqualSizeChunks (labelCell f c) h :=
    Classical.choice (nonempty_equalSizeChunks (labelCell f c) h)
  let A : (Σ c, Fin ((labelCell f c).card / h)) → Finset X :=
    fun i => (P i.1).chunk i.2
  let R := Finset.univ.biUnion fun c => (P c).remainder
  have hsep (c d : C) (hcd : c ≠ d) {S T : Finset X}
      (hS : S ⊆ labelCell f c) (hT : T ⊆ labelCell f d) : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hcd (((mem_labelCell f c x).mp (hS hx)).symm.trans
      ((mem_labelCell f d x).mp (hT hy)))
  have hRcell (c : C) : R ∩ labelCell f c = (P c).remainder := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxR, hxc⟩ := Finset.mem_inter.mp hx
      obtain ⟨d, _, hxd⟩ := Finset.mem_biUnion.mp hxR
      have hd : d = c := ((mem_labelCell f d x).mp
        ((P d).remainder_subset hxd)).symm.trans ((mem_labelCell f c x).mp hxc)
      subst d
      exact hxd
    · intro hx
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hx⟩, (P c).remainder_subset hx⟩
  refine ⟨A, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(P i.1).chunk_card i.2, (P i.1).chunk_subset i.2⟩
  · rintro ⟨c, i⟩ ⟨d, j⟩ hij
    by_cases hcd : c = d
    · subst d
      apply (P c).disjoint i j
      intro heq
      subst j
      exact hij rfl
    · exact hsep c d hcd ((P c).chunk_subset i) ((P d).chunk_subset j)
  · rintro ⟨c, i⟩
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxc : x ∈ labelCell f c := (P c).chunk_subset i hx
    have hxR : x ∈ (P c).remainder := by
      rw [← hRcell c]
      exact Finset.mem_inter.mpr ⟨hy, hxc⟩
    exact Finset.disjoint_left.mp ((P c).disjoint_remainder i) hx hxR
  · apply Finset.Subset.antisymm (Finset.subset_univ _)
    intro x _
    have hxc : x ∈ labelCell f (f x) := (mem_labelCell f (f x) x).mpr rfl
    rw [← (P (f x)).cover] at hxc
    obtain hx | hx := Finset.mem_union.mp hxc
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨⟨f x, i⟩, Finset.mem_univ _, hi⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨f x, Finset.mem_univ _, hx⟩)
  · calc
      R.card = ∑ c, (P c).remainder.card := by
        apply Finset.card_biUnion
        intro c _ d _ hcd
        exact hsep c d hcd (P c).remainder_subset (P d).remainder_subset
      _ ≤ ∑ _c : C, (h - 1) :=
        Finset.sum_le_sum fun c _ => (P c).remainder_card_le hh
      _ = Fintype.card C * (h - 1) := by simp
  · intro c
    rw [hRcell c]
    exact (P c).remainder_card

end SingletonTransfer.Regularity
