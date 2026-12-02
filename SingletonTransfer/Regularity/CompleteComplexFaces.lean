module

public import SingletonTransfer.Regularity.ComplexDomains
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset

/-!
# Complete finite complexes and their layer counts

The complete pattern through rank `s` contains every nonempty index face
of size at most `s`. Grouping these actual faces by their cardinality gives
the exact binomial exponents and error multiplicities used in counting.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators

universe u

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I]

/-- All nonempty faces of the index set through the prescribed rank. -/
def completeFaces (s : ℕ) : Finset (Finset I) :=
  Finset.univ.filter fun X => 0 < X.card ∧ X.card ≤ s

@[simp] theorem mem_completeFaces (s : ℕ) (X : Finset I) :
    X ∈ completeFaces (I := I) s ↔ 0 < X.card ∧ X.card ≤ s := by
  simp only [completeFaces, Finset.mem_filter, Finset.mem_univ, true_and]

theorem completeFaces_positive (s : ℕ) :
    ∀ X ∈ completeFaces (I := I) s, 0 < X.card :=
  fun X hX => ((mem_completeFaces s X).mp hX).1

theorem completeFaces_downClosed (s : ℕ) : DownClosed (completeFaces (I := I) s) := by
  intro X hX Y hYX hY
  exact (mem_completeFaces s Y).mpr ⟨hY,
    (Finset.card_le_card hYX).trans ((mem_completeFaces s X).mp hX).2⟩

@[simp] theorem completeFaces_zero : completeFaces (I := I) 0 = ∅ := by
  ext X
  simp only [mem_completeFaces, Finset.notMem_empty, iff_false, not_and]
  omega

theorem completeFaces_mono {s t : ℕ} (hst : s ≤ t) :
    completeFaces (I := I) s ⊆ completeFaces t := by
  intro X hX
  exact (mem_completeFaces t X).mpr
    ⟨((mem_completeFaces s X).mp hX).1, ((mem_completeFaces s X).mp hX).2.trans hst⟩

/-- The faces in one positive rank form the actual powerset-card family. -/
theorem completeFaces_filter_card (s j : ℕ) (hj : j ∈ Finset.Icc 1 s) :
    (completeFaces (I := I) s).filter (fun X => X.card = j) =
      Finset.powersetCard j (Finset.univ : Finset I) := by
  ext X
  simp only [Finset.mem_filter, mem_completeFaces, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro hX
    rw [hX]
    exact ⟨⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩, rfl⟩

/-- The number of actual faces of each rank is the binomial coefficient. -/
theorem card_completeFaces_filter (s j : ℕ) (hj : j ∈ Finset.Icc 1 s) :
    ((completeFaces (I := I) s).filter (fun X => X.card = j)).card =
      (Fintype.card I).choose j := by
  rw [completeFaces_filter_card s j hj, Finset.card_powersetCard, Finset.card_univ]

/-- The product of layer densities has one factor for every actual face. -/
theorem prod_completeFaces_by_card (s : ℕ) (d : ℕ → ℝ) :
    (∏ X ∈ completeFaces (I := I) s, d X.card) =
      ∏ j ∈ Finset.Icc 1 s, d j ^ (Fintype.card I).choose j := by
  have hmap : ∀ X ∈ completeFaces (I := I) s, X.card ∈ Finset.Icc 1 s := by
    intro X hX
    exact Finset.mem_Icc.mpr ((mem_completeFaces s X).mp hX)
  rw [← Finset.prod_fiberwise_of_maps_to' hmap d]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finset.prod_const, card_completeFaces_filter s j hj]

/-- The total local error has the corresponding binomial multiplicities. -/
theorem sum_completeFaces_by_card (s : ℕ) (δ : ℕ → ℝ) :
    (∑ X ∈ completeFaces (I := I) s, δ X.card) =
      ∑ j ∈ Finset.Icc 1 s, ((Fintype.card I).choose j : ℝ) * δ j := by
  have hmap : ∀ X ∈ completeFaces (I := I) s, X.card ∈ Finset.Icc 1 s := by
    intro X hX
    exact Finset.mem_Icc.mpr ((mem_completeFaces s X).mp hX)
  rw [← Finset.sum_fiberwise_of_maps_to' hmap δ]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_const, card_completeFaces_filter s j hj, nsmul_eq_mul]

/-- Full one-vertex relations contribute the factor one and can be omitted. -/
theorem prod_completeFaces_by_card_from_two (s : ℕ) (d : ℕ → ℝ) (h1 : d 1 = 1) :
    (∏ X ∈ completeFaces (I := I) s, d X.card) =
      ∏ j ∈ Finset.Icc 2 s, d j ^ (Fintype.card I).choose j := by
  rw [prod_completeFaces_by_card]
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

/-- Exact one-vertex relations contribute zero to the error budget. -/
theorem sum_completeFaces_by_card_from_two (s : ℕ) (δ : ℕ → ℝ) (h1 : δ 1 = 0) :
    (∑ X ∈ completeFaces (I := I) s, δ X.card) =
      ∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j := by
  rw [sum_completeFaces_by_card]
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j hj hjnot
    have hj1 : j = 1 := by
      simp only [Finset.mem_Icc] at hj hjnot
      omega
    subst j
    simp [h1]

end SingletonTransfer.Regularity.PartiteComplex
