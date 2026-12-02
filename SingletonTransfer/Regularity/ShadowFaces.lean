module

public import SingletonTransfer.Regularity.CompleteComplexFaces

/-!
# The actual lower shadow of a finite uniform hypergraph

Only faces contained in an edge are prescribed. The ambient vertex type
is unchanged, so isolated vertices remain unrestricted counting factors.
Grouping the lower faces by size gives the shadow exponents in the
manuscript's strong counting formula.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators

universe u

attribute [local instance] Classical.propDecidable

variable {I : Type u} [DecidableEq I] [Fintype I] {k : ℕ}

/-- All rank-`j` index faces contained in at least one hypergraph edge. -/
def shadowFaces (F : KGraph k I) (j : ℕ) : Finset (Finset I) :=
  Finset.univ.filter fun Y => Y.card = j ∧ ∃ e ∈ F.edges, Y ⊆ e

@[simp] theorem mem_shadowFaces (F : KGraph k I) (j : ℕ) (Y : Finset I) :
    Y ∈ shadowFaces F j ↔ Y.card = j ∧ ∃ e ∈ F.edges, Y ⊆ e := by
  simp only [shadowFaces, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The nonempty proper lower shadow, with no conditions on isolates. -/
def lowerShadow (F : KGraph k I) : Finset (Finset I) :=
  Finset.univ.filter fun Y => 0 < Y.card ∧ Y.card < k ∧ ∃ e ∈ F.edges, Y ⊆ e

@[simp] theorem mem_lowerShadow (F : KGraph k I) (Y : Finset I) :
    Y ∈ lowerShadow F ↔ 0 < Y.card ∧ Y.card < k ∧ ∃ e ∈ F.edges, Y ⊆ e := by
  simp only [lowerShadow, Finset.mem_filter, Finset.mem_univ, true_and]

theorem lowerShadow_positive (F : KGraph k I) :
    ∀ Y ∈ lowerShadow F, 0 < Y.card :=
  fun Y hY => ((mem_lowerShadow F Y).mp hY).1

theorem lowerShadow_rank (F : KGraph k I) :
    ∀ Y ∈ lowerShadow F, Y.card < k :=
  fun Y hY => ((mem_lowerShadow F Y).mp hY).2.1

theorem lowerShadow_downClosed (F : KGraph k I) : DownClosed (lowerShadow F) := by
  intro Y hY Z hZY hZ
  obtain ⟨_, hcard, e, he, hYe⟩ := (mem_lowerShadow F Y).mp hY
  exact (mem_lowerShadow F Z).mpr
    ⟨hZ, (Finset.card_le_card hZY).trans_lt hcard, e, he, hZY.trans hYe⟩

theorem proper_mem_lowerShadow (F : KGraph k I) {e : Finset I} (he : e ∈ F.edges)
    {Y : Finset I} (hYe : Y ⊆ e) (hY : 0 < Y.card) (hcard : Y.card < e.card) :
    Y ∈ lowerShadow F := by
  exact (mem_lowerShadow F Y).mpr ⟨hY, by rwa [F.uniform e he] at hcard, e, he, hYe⟩

/-- Each positive lower rank is exactly the corresponding shadow. -/
theorem lowerShadow_filter_card (F : KGraph k I) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (k - 1)) :
    (lowerShadow F).filter (fun Y => Y.card = j) = shadowFaces F j := by
  ext Y
  simp only [Finset.mem_filter, mem_lowerShadow, mem_shadowFaces]
  constructor
  · rintro ⟨⟨_, _, hY⟩, hjY⟩
    exact ⟨hjY, hY⟩
  · rintro ⟨hjY, hY⟩
    have hj' := Finset.mem_Icc.mp hj
    exact ⟨⟨by omega, by omega, hY⟩, hjY⟩

/-- One density factor is present for each actual shadow face. -/
theorem prod_lowerShadow_by_card (F : KGraph k I) (d : ℕ → ℝ) :
    (∏ Y ∈ lowerShadow F, d Y.card) =
      ∏ j ∈ Finset.Icc 1 (k - 1), d j ^ (shadowFaces F j).card := by
  have hmap : ∀ Y ∈ lowerShadow F, Y.card ∈ Finset.Icc 1 (k - 1) := by
    intro Y hY
    obtain ⟨hpos, hlt, _⟩ := (mem_lowerShadow F Y).mp hY
    exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
  rw [← Finset.prod_fiberwise_of_maps_to' hmap d]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finset.prod_const, lowerShadow_filter_card F hj]

/-- Full vertex classes contribute density one; the shadow product then
starts at rank two exactly as in the hypergraph counting statement. -/
theorem prod_lowerShadow_by_card_from_two (F : KGraph k I) (d : ℕ → ℝ)
    (h1 : d 1 = 1) :
    (∏ Y ∈ lowerShadow F, d Y.card) =
      ∏ j ∈ Finset.Icc 2 (k - 1), d j ^ (shadowFaces F j).card := by
  rw [prod_lowerShadow_by_card]
  symm
  apply Finset.prod_subset
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j hj hjnot
    have hj1 : j = 1 := by
      simp only [Finset.mem_Icc] at hj hjnot
      omega
    subst j
    simp [h1]

/-- An edgeless graph prescribes no lower faces, retaining its ambient
vertices as completely free choices. -/
theorem lowerShadow_eq_empty_of_no_edges (F : KGraph k I) (hF : F.edges = ∅) :
    lowerShadow F = ∅ := by
  ext Y
  simp [mem_lowerShadow, hF]

end SingletonTransfer.Regularity.PartiteComplex
