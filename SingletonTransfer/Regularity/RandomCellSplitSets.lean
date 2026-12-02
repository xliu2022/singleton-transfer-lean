module

public import SingletonTransfer.Regularity.RandomCellSplit

/-!
# Actual finite cells from random colours

The random colour map lives on the subtype of an actual finite source set.
Its fibres are finite subsets of the original ambient type. Tests are
intersected with the source before applying the finite concentration bound.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open scoped BigOperators

universe u v

variable {X : Type u} [DecidableEq X] {q : ℕ}

/-- The actual ambient subset receiving colour `c`. -/
def cell (E : Finset X) (χ : E → Fin q) (c : Fin q) : Finset X :=
  ((Finset.univ : Finset E).filter (fun x => χ x = c)).map
    ⟨Subtype.val, Subtype.val_injective⟩

omit [DecidableEq X] in
@[simp] theorem mem_cell (E : Finset X) (χ : E → Fin q) (c : Fin q) (x : X) :
    x ∈ cell E χ c ↔ ∃ hx : x ∈ E, χ ⟨x, hx⟩ = c := by
  simp only [cell, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, hc⟩
    exact ⟨⟨x, hx⟩, hc, rfl⟩

omit [DecidableEq X] in
theorem cell_subset (E : Finset X) (χ : E → Fin q) (c : Fin q) :
    cell E χ c ⊆ E := by
  intro x hx
  exact (mem_cell E χ c x).mp hx |>.choose

omit [DecidableEq X] in
theorem cells_pairwise_disjoint (E : Finset X) (χ : E → Fin q) :
    Pairwise (fun c d => Disjoint (cell E χ c) (cell E χ d)) := by
  intro c d hcd
  apply Finset.disjoint_left.mpr
  intro x hc hd
  obtain ⟨hx, hc⟩ := (mem_cell E χ c x).mp hc
  obtain ⟨_, hd⟩ := (mem_cell E χ d x).mp hd
  exact hcd (hc.symm.trans hd)

@[simp] theorem biUnion_cells (E : Finset X) (χ : E → Fin q) :
    Finset.univ.biUnion (cell E χ) = E := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc⟩
    exact cell_subset E χ c hc
  · intro hx
    exact ⟨χ ⟨x, hx⟩, (mem_cell E χ _ x).mpr ⟨hx, rfl⟩⟩

/-- An ambient test restricted to the source subtype. -/
def restrictedTest (E S : Finset X) : Finset E :=
  Finset.univ.filter (fun x => x.val ∈ S)

@[simp] theorem mem_restrictedTest (E S : Finset X) (x : E) :
    x ∈ restrictedTest E S ↔ x.val ∈ S := by
  simp [restrictedTest]

theorem map_restrictedTest (E S : Finset X) :
    (restrictedTest E S).map ⟨Subtype.val, Subtype.val_injective⟩ = E ∩ S := by
  ext x
  simp only [Finset.mem_map, mem_restrictedTest, Function.Embedding.coeFn_mk,
    Finset.mem_inter]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, hs⟩
    exact ⟨⟨x, hx⟩, hs, rfl⟩

@[simp] theorem card_restrictedTest (E S : Finset X) :
    (restrictedTest E S).card = (E ∩ S).card := by
  rw [← map_restrictedTest E S, Finset.card_map]

theorem map_filtered_restrictedTest (E S : Finset X) (χ : E → Fin q) (c : Fin q) :
    ((restrictedTest E S).filter (fun x => χ x = c)).map
      ⟨Subtype.val, Subtype.val_injective⟩ = cell E χ c ∩ S := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, mem_restrictedTest,
    Function.Embedding.coeFn_mk, Finset.mem_inter, mem_cell]
  constructor
  · rintro ⟨y, ⟨hy, hc⟩, rfl⟩
    exact ⟨⟨y.property, hc⟩, hy⟩
  · rintro ⟨⟨hx, hc⟩, hs⟩
    exact ⟨⟨x, hx⟩, ⟨hs, hc⟩, rfl⟩

/-- Counts in an actual cell are precisely the random variables used above. -/
theorem colourCount_restrictedTest (E S : Finset X) (χ : E → Fin q) (c : Fin q) :
    colourCount χ (restrictedTest E S) c = ((cell E χ c ∩ S).card : ℝ) := by
  unfold colourCount
  rw [← map_filtered_restrictedTest E S χ c, Finset.card_map]

/-- One actual partition simultaneously controls every colour and test.
No concentration or existence assumption is hidden in this statement. -/
theorem exists_split_test_counts {A : Type v} [Fintype A]
    (E : Finset X) (hE : E.Nonempty) (hq : 0 < q) (S : A → Finset X)
    {η : ℝ} (hη : 0 ≤ η)
    (hfailure : 2 * (q : ℝ) * Fintype.card A *
      Real.exp (-2 * η ^ 2 / E.card) < 1) :
    ∃ χ : E → Fin q, ∀ c a,
      |((cell E χ c ∩ S a).card : ℝ) - (E ∩ S a).card / (q : ℝ)| < η := by
  let : Nonempty E := hE.to_subtype
  obtain ⟨χ, hχ⟩ := exists_colour_test_counts hq (restrictedTest E ∘ S) hη
    (by simpa only [Fintype.card_coe] using hfailure)
  refine ⟨χ, fun c a => ?_⟩
  simpa only [Function.comp_apply, colourCount_restrictedTest, card_restrictedTest]
    using hχ c a

/-- Adding the whole source as one extra test also controls every cell size. -/
theorem exists_split_test_counts_and_sizes {A : Type v} [Fintype A]
    (E : Finset X) (hE : E.Nonempty) (hq : 0 < q) (S : A → Finset X)
    {η : ℝ} (hη : 0 ≤ η)
    (hfailure : 2 * (q : ℝ) * (Fintype.card A + 1) *
      Real.exp (-2 * η ^ 2 / E.card) < 1) :
    ∃ χ : E → Fin q,
      (∀ c, |((cell E χ c).card : ℝ) - E.card / (q : ℝ)| < η) ∧
      (∀ c a, |((cell E χ c ∩ S a).card : ℝ) - (E ∩ S a).card / (q : ℝ)| < η) := by
  let tests : Option A → Finset X := fun a => a.elim E S
  obtain ⟨χ, hχ⟩ := exists_split_test_counts E hE hq tests hη
    (by simpa only [Fintype.card_option, Nat.cast_add, Nat.cast_one] using hfailure)
  refine ⟨χ, ?_, fun c a => hχ c (some a)⟩
  intro c
  have hc := hχ c none
  simpa only [tests, Option.elim_none, Finset.inter_eq_left.mpr (cell_subset E χ c),
    Finset.inter_self] using hc

/-- An empty actual source admits exact zero test counts, even with no colours. -/
theorem exists_split_test_counts_empty {A : Type v} (E : Finset X) (hE : E = ∅)
    (S : A → Finset X) :
    ∃ χ : E → Fin q, ∀ c a,
      ((cell E χ c ∩ S a).card : ℝ) = (E ∩ S a).card / (q : ℝ) := by
  subst E
  let χ : (∅ : Finset X) → Fin q := fun x => False.elim (Finset.notMem_empty x.val x.property)
  refine ⟨χ, fun c a => ?_⟩
  have hc : cell ∅ χ c = ∅ := Finset.subset_empty.mp (cell_subset ∅ χ c)
  simp [hc]

end SingletonTransfer.Regularity.RandomSplit
