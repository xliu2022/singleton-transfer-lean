module

public import SingletonTransfer.Structure.CancellativeStabilityFrame
public import SingletonTransfer.Structure.GraphTriangleCoreRestriction

/-!
# Quantitative color cores and selection of one retained flipped class

All estimates refer to the actual induced union graph on the retained set.
The original hypergraph anchors need not lie in that set. A nonempty
flipped class supplies a vertex whose few external non-neighbours contain
each other flipped class, so both discarded flipped classes have size at
most `3 ε |R|`. No square-root or maximal-class assumption is needed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph.CancellativeColorFrame

open Structure
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u} [DecidableEq V] {H : KGraph 3 V}
  (F : CancellativeColorFrame H)

theorem corePart_subset (R : Finset V) (i : Fin 3) : F.corePart R i ⊆ R :=
  Finset.filter_subset _ _

theorem corePart_eq_restricted (R : Finset V) (i : Fin 3) :
    F.corePart R i = restrictedTriangleCoreAt F.graph R
      (F.reference (nextTripleColor i)) (F.reference (prevTripleColor i)) := by
  ext x
  simp only [mem_corePart, mem_restrictedTriangleCoreAt,
    F.graph.adj_comm x (F.reference (nextTripleColor i)),
    F.graph.adj_comm x (F.reference (prevTripleColor i))]

theorem corePart_eq_restricted_of_distinct (R : Finset V) {i j k : Fin 3}
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) :
    F.corePart R i = restrictedTriangleCoreAt F.graph R (F.reference j) (F.reference k) := by
  rw [F.corePart_eq_restricted]
  rcases tripleColor_two_orders hji hki hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact restrictedTriangleCoreAt_comm F.graph R _ _

theorem coreParts_union_eq (R : Finset V) :
    Finset.univ.biUnion (F.corePart R) = F.corePart R 0 ∪ F.corePart R 1 ∪ F.corePart R 2 := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

theorem corePart_card_lower (R : Finset V) (hR : ∀ i, F.reference i ∈ R)
    {ε : ℝ} (hdeg : ∀ v : (R : Set V), ((2 : ℝ) / 3 - ε) * R.card ≤
      (F.graph.induce (R : Set V)).degree v) (i : Fin 3) :
    (1 / 3 - 2 * ε) * R.card ≤ (F.corePart R i).card := by
  rw [F.corePart_eq_restricted]
  exact restrictedTriangleCoreAt_card_lower F.graph R
    ⟨F.reference (nextTripleColor i), hR _⟩ ⟨F.reference (prevTripleColor i), hR _⟩ hdeg

theorem corePart_card_upper (h4 : F.graph.CliqueFree 4) (R : Finset V)
    (hR : ∀ i, F.reference i ∈ R) {ε : ℝ}
    (hdeg : ∀ v : (R : Set V), ((2 : ℝ) / 3 - ε) * R.card ≤
      (F.graph.induce (R : Set V)).degree v) (i : Fin 3) :
    ((F.corePart R i).card : ℝ) ≤ (1 / 3 + ε) * R.card := by
  rw [F.corePart_eq_restricted]
  exact restrictedTriangleCoreAt_card_upper F.graph h4 R
    ⟨F.reference i, hR _⟩ ⟨F.reference (nextTripleColor i), hR _⟩
    ⟨F.reference (prevTripleColor i), hR _⟩
    (F.reference_adj_of_ne (nextTripleColor_ne i).symm)
    (F.reference_adj_of_ne (prevTripleColor_ne i).symm) (F.reference_adj i) hdeg

theorem coreParts_coverage (h4 : F.graph.CliqueFree 4) (R : Finset V)
    (hR : ∀ i, F.reference i ∈ R) {ε : ℝ}
    (hdeg : ∀ v : (R : Set V), ((2 : ℝ) / 3 - ε) * R.card ≤
      (F.graph.induce (R : Set V)).degree v) :
    (1 - 3 * ε) * R.card ≤ ((Finset.univ.biUnion (F.corePart R)).card : ℝ) := by
  rw [F.coreParts_union_eq,
    F.corePart_eq_restricted_of_distinct R (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide),
    F.corePart_eq_restricted_of_distinct R (i := 1) (j := 0) (k := 2)
      (by decide) (by decide) (by decide),
    F.corePart_eq_restricted_of_distinct R (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide)]
  exact restrictedTriangleCore_coverage F.graph h4 R
    ⟨F.reference 0, hR _⟩ ⟨F.reference 1, hR _⟩ ⟨F.reference 2, hR _⟩
    (F.reference_adj_of_ne (by decide)) (F.reference_adj_of_ne (by decide))
    (F.reference_adj_of_ne (by decide)) hdeg

variable [Fintype V]

theorem coreParts_complement_card_le (h4 : F.graph.CliqueFree 4) (R : Finset V)
    (hR : ∀ i, F.reference i ∈ R) {ε : ℝ}
    (hdeg : ∀ v : (R : Set V), ((2 : ℝ) / 3 - ε) * R.card ≤
      (F.graph.induce (R : Set V)).degree v) :
    ((Finset.univ \ Finset.univ.biUnion (F.corePart R)).card : ℝ) ≤
      (Finset.univ \ R).card + 3 * ε * R.card := by
  have hcov := F.coreParts_coverage h4 R hR hdeg
  have hU := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (Finset.univ.biUnion (F.corePart R)))
  have hR' := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
  have hU' : ((Finset.univ \ Finset.univ.biUnion (F.corePart R)).card : ℝ) +
      (Finset.univ.biUnion (F.corePart R)).card = Fintype.card V := by
    exact_mod_cast hU
  have hR'' : ((Finset.univ \ R).card : ℝ) + R.card = Fintype.card V := by
    exact_mod_cast hR'
  nlinarith

/-- Uniform missing-neighbour control between any two actual restricted cores. -/
theorem corePart_cross_nonNeighbors (h4 : F.graph.CliqueFree 4) (R : Finset V)
    (hR : ∀ i, F.reference i ∈ R) {ε : ℝ}
    (hdeg : ∀ v : (R : Set V), ((2 : ℝ) / 3 - ε) * R.card ≤
      (F.graph.induce (R : Set V)).degree v) {i j : Fin 3} (hij : i ≠ j)
    {x : V} (hx : x ∈ F.corePart R i) :
    ((F.corePart R j \ F.graph.neighborFinset x).card : ℝ) ≤ 3 * ε * R.card := by
  obtain ⟨k, hki, hkj⟩ := exists_third_tripleColor i j
  rw [F.corePart_eq_restricted_of_distinct R hij hkj hki.symm]
  apply restrictedTriangleCore_cross_nonNeighbors F.graph h4 R
    ⟨F.reference i, hR _⟩ ⟨F.reference j, hR _⟩ ⟨F.reference k, hR _⟩
    (F.reference_adj_of_ne hij) (F.reference_adj_of_ne hki.symm)
    (F.reference_adj_of_ne hkj.symm) ?_ hdeg
  rwa [F.corePart_eq_restricted_of_distinct R hij.symm hki hkj.symm] at hx

/-- One actual flipped vertex bounds every flipped class in a different part. -/
theorem flippedPart_card_le_of_other_nonempty (hH : H.Cancellative)
    (h4 : F.graph.CliqueFree 4) (R : Finset V) (hR : ∀ i, F.reference i ∈ R) {ε : ℝ}
    (hdeg : ∀ v : (R : Set V), ((2 : ℝ) / 3 - ε) * R.card ≤
      (F.graph.induce (R : Set V)).degree v) {i j : Fin 3} (hij : i ≠ j)
    (hi : (F.flippedPart R i).Nonempty) :
    ((F.flippedPart R j).card : ℝ) ≤ 3 * ε * R.card := by
  obtain ⟨x, hx⟩ := hi
  have hsub : F.flippedPart R j ⊆ F.corePart R j \ F.graph.neighborFinset x := by
    intro y hy
    refine Finset.mem_sdiff.mpr ⟨F.flippedPart_subset_corePart R j hy, ?_⟩
    intro hxy
    exact F.flippedParts_not_adj hH R hx hy ((F.graph.mem_neighborFinset x y).mp hxy)
  have hc : ((F.flippedPart R j).card : ℝ) ≤
      (F.corePart R j \ F.graph.neighborFinset x).card := by
    exact_mod_cast Finset.card_le_card hsub
  exact hc.trans (F.corePart_cross_nonNeighbors h4 R hR hdeg hij
    (F.flippedPart_subset_corePart R i hx))

/-- Choose the sole potentially large flipped class from the actual finite sets. -/
theorem exists_main_flippedPart (hH : H.Cancellative) (h4 : F.graph.CliqueFree 4)
    (R : Finset V) (hR : ∀ i, F.reference i ∈ R) {ε : ℝ} (hε : 0 ≤ ε)
    (hdeg : ∀ v : (R : Set V), ((2 : ℝ) / 3 - ε) * R.card ≤
      (F.graph.induce (R : Set V)).degree v) :
    ∃ i : Fin 3, ∀ j : Fin 3, j ≠ i → ((F.flippedPart R j).card : ℝ) ≤ 3 * ε * R.card := by
  by_cases h : ∃ i : Fin 3, (F.flippedPart R i).Nonempty
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, fun j hji => F.flippedPart_card_le_of_other_nonempty hH h4 R hR hdeg hji.symm hi⟩
  · refine ⟨0, fun j _ => ?_⟩
    have hj : F.flippedPart R j = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hj => h ⟨j, hj⟩)
    rw [hj, Finset.card_empty, Nat.cast_zero]
    positivity

end SingletonTransfer.KGraph.CancellativeColorFrame
