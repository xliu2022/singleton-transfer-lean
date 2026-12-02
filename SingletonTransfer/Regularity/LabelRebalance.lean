module

public import SingletonTransfer.Regularity.PrescribedLabels

/-!
# Exact rebalancing of finite labels

Keep as many points as possible in each old fibre, then allocate the remaining
points to the deficient fibres. The number of changed labels is at most the
total excess above the prescribed target sizes.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {X : Type u} {C : Type v} [Fintype X] [Fintype C]

/-- Prescribed fibre sizes can be attained by moving at most the total excess. -/
theorem exists_label_rebalance (f : X → C) (n : C → ℕ)
    (hn : ∑ c, n c = Fintype.card X) :
    ∃ g : X → C, (∀ c, (labelCell g c).card = n c) ∧
      (Finset.univ.filter fun x => g x ≠ f x).card ≤
        ∑ c, ((labelCell f c).card - n c) := by
  classical
  choose K hK hKcard using fun c : C =>
    Finset.exists_subset_card_eq
      (s := labelCell f c) (Nat.min_le_left (labelCell f c).card (n c))
  have hKn (c : C) : (K c).card ≤ n c := by
    rw [hKcard c]
    exact Nat.min_le_right _ _
  have hKdisj (c d : C) (hcd : c ≠ d) : Disjoint (K c) (K d) := by
    apply Finset.disjoint_left.mpr
    intro x hxc hxd
    exact hcd (((mem_labelCell f c x).mp (hK c hxc)).symm.trans
      ((mem_labelCell f d x).mp (hK d hxd)))
  let kept := Finset.univ.biUnion K
  let rest := (Finset.univ : Finset X) \ kept
  have hkeptcard : kept.card = ∑ c, (K c).card := by
    apply Finset.card_biUnion
    intro c _ d _ hcd
    exact hKdisj c d hcd
  have hrestcard : rest.card = Fintype.card X - ∑ c, (K c).card := by
    change ((Finset.univ : Finset X) \ kept).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ kept),
      Finset.card_univ, hkeptcard]
  have hdef : ∑ c, (n c - (K c).card) = rest.card := by
    rw [Finset.sum_tsub_distrib _ (fun c _ => hKn c), hn, hrestcard]
  obtain ⟨A, hA, hAcard, hAdisj, hAcover⟩ :=
    exists_partition_card rest (fun c => n c - (K c).card) hdef
  have hKA (c d : C) : Disjoint (K c) (A d) := by
    apply Finset.disjoint_left.mpr
    intro x hxc hxd
    have hxrest := hA d hxd
    have hxkept : x ∈ kept := Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hxc⟩
    exact (Finset.mem_sdiff.mp hxrest).2 hxkept
  let G (c : C) := K c ∪ A c
  have hGcard (c : C) : (G c).card = n c := by
    change (K c ∪ A c).card = n c
    rw [Finset.card_union_of_disjoint (hKA c c), hAcard c]
    exact Nat.add_sub_of_le (hKn c)
  have hGdisj (c d : C) (hcd : c ≠ d) : Disjoint (G c) (G d) := by
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hKdisj c d hcd, hKA c d⟩,
        Finset.disjoint_union_right.mpr ⟨(hKA d c).symm, hAdisj c d hcd⟩⟩
  have hGcover : Finset.univ.biUnion G = Finset.univ := by
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    intro x _
    by_cases hx : x ∈ kept
    · obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_union_left _ hc⟩
    · have hxrest : x ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [← hAcover] at hxrest
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hxrest
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_union_right _ hc⟩
  obtain ⟨g, hg⟩ := exists_label_cells G hGdisj hGcover
  refine ⟨g, fun c => (congrArg Finset.card (hg c)).trans (hGcard c), ?_⟩
  have hchange : (Finset.univ.filter fun x => g x ≠ f x) ⊆ rest := by
    intro x hx
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ x, ?_⟩
    intro hxkept
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hxkept
    have hfc : f x = c := (mem_labelCell f c x).mp (hK c hc)
    have hgc : g x = c := by
      apply (mem_labelCell g c x).mp
      rw [hg c]
      exact Finset.mem_union_left _ hc
    exact (Finset.mem_filter.mp hx).2 (hgc.trans hfc.symm)
  have hexcess : rest.card = ∑ c, ((labelCell f c).card - n c) := by
    rw [hrestcard, ← sum_labelCell_card f,
      ← Finset.sum_tsub_distrib _ (fun c _ => Finset.card_le_card (hK c))]
    apply Finset.sum_congr rfl
    intro c _
    rw [hKcard c]
    omega
  exact (Finset.card_le_card hchange).trans_eq hexcess

end SingletonTransfer.Regularity
