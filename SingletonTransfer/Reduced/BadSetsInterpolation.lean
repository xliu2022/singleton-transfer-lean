module

public import SingletonTransfer.Hypergraph.Faces
public import Mathlib.Data.Prod.Lex

/-!
# Interpolating a prescribed set of positions

The lexicographic host has `k` blocks of size `2*m+1`.  The last point
of each of the first `k-1` blocks is an anchor.  Fewer than `m` excluded
points leave enough room to place every other position in its proper block.
-/

@[expose] public section

namespace SingletonTransfer.BadSets

/-- Ordered blocks used by the simultaneous avoidance argument. -/
abbrev BlockHost (k m : ℕ) := Fin k ×ₗ Fin (2 * m + 1)

/-- The fixed anchor in each block except the final block. -/
def anchorEmbedding (k m : ℕ) : Fin (k - 1) ↪ BlockHost k m where
  toFun j := toLex (Fin.castLE (Nat.sub_le k 1) j, Fin.last (2 * m))
  inj' := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun x : BlockHost k m => ((ofLex x).1 : ℕ)) hij

/-- The anchor face is independent of the prescribed positions. -/
def anchors (k m : ℕ) : Face (k - 1) (BlockHost k m) :=
  ⟨Finset.univ.map (anchorEmbedding k m), by simp⟩

/-- A set of prescribed positions can be sent to the fixed anchors while
all remaining positions avoid any set of fewer than `m` host points. -/
theorem exists_interpolating (k m : ℕ) (hk : 0 < k)
    (L : Face (k - 1) (Fin m)) (D : Finset (BlockHost k m))
    (hD : D.card < m) :
    ∃ g : Fin m ↪o BlockHost k m,
      Face.map g.toEmbedding L = anchors k m ∧
        ∀ z : Fin m, z ∉ L.val → g z ∉ D := by
  classical
  let block (a : Fin k) : Fin (2 * m) ↪ BlockHost k m :=
    ⟨fun b => toLex (a, b.castSucc), by
      intro b c hbc
      apply Fin.ext
      exact congrArg (fun x : BlockHost k m => ((ofLex x).2 : ℕ)) hbc⟩
  let good (a : Fin k) : Finset (Fin (2 * m)) :=
    Finset.univ.filter fun b => block a b ∉ D
  have hgood (a : Fin k) : m ≤ (good a).card := by
    let bad : Finset (Fin (2 * m)) :=
      Finset.univ.filter fun b => block a b ∈ D
    have hbad : bad.card ≤ D.card := by
      rw [← Finset.card_map (block a)]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hb).2
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * m)))) (p := fun b => block a b ∈ D)
    change bad.card + (good a).card = _ at hsum
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    omega
  let chooseGood (a : Fin k) : Fin m ↪o Fin (2 * m) :=
    (good a).orderEmbOfCardLe (hgood a)
  have hchooseGood (a : Fin k) (z : Fin m) : block a (chooseGood a z) ∉ D :=
    (Finset.mem_filter.mp ((good a).orderEmbOfCardLe_mem (hgood a) z)).2
  let rank (z : Fin m) : Fin k :=
    ⟨(L.val.filter fun x => x < z).card, by
      have h := Finset.card_filter_le L.val (fun x => x < z)
      rw [L.property] at h
      omega⟩
  have rank_mono : Monotone rank := by
    intro z w hzw
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 hzw⟩
  have rank_strict (z w : Fin m) (hz : z ∈ L.val) (hzw : z < w) :
      rank z < rank w := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hzw⟩
    · intro heq
      have : z ∈ L.val.filter fun x => x < z :=
        heq ▸ Finset.mem_filter.mpr ⟨hz, hzw⟩
      exact (lt_irrefl z) (Finset.mem_filter.mp this).2
  have rank_anchor (z : Fin m) (hz : z ∈ L.val) : (rank z).val < k - 1 := by
    have hlt : (L.val.filter fun x => x < z).card < L.val.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have : z ∈ L.val.filter fun x => x < z := by
        rw [heq]
        exact hz
      exact (lt_irrefl z) (Finset.mem_filter.mp this).2
    simpa only [rank, L.property] using hlt
  let point (z : Fin m) : BlockHost k m :=
    toLex (rank z, if z ∈ L.val then Fin.last (2 * m)
      else (chooseGood (rank z) z).castSucc)
  have point_strict : StrictMono point := by
    intro z w hzw
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases lt_or_eq_of_le (rank_mono hzw.le) with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hz : z ∉ L.val := by
        intro hz
        exact (ne_of_lt (rank_strict z w hz hzw)) heq
      simp only [ite_eq_right hz]
      by_cases hw : w ∈ L.val
      · simp only [ite_eq_left hw]
        exact Fin.castSucc_lt_last _
      · simp only [ite_eq_right hw]
        rw [heq]
        exact (chooseGood (rank w)).strictMono hzw
  let g : Fin m ↪o BlockHost k m := OrderEmbedding.ofStrictMono point point_strict
  refine ⟨g, ?_, ?_⟩
  · apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
      refine Finset.mem_map.mpr ⟨⟨(rank z).val, rank_anchor z hz⟩,
        Finset.mem_univ _, ?_⟩
      change toLex (_, Fin.last (2 * m)) = point z
      simp only [point, ite_eq_left hz]
      rfl
    · simp only [Face.map_val, anchors, Finset.card_map, Finset.card_univ,
        Fintype.card_fin, L.property]
      exact le_rfl
  · intro z hz
    change point z ∉ D
    simp only [point, ite_eq_right hz]
    exact hchooseGood (rank z) z

end SingletonTransfer.BadSets
