module

public import SingletonTransfer.Regularity.RegularitySlicing
public import SingletonTransfer.Regularity.LabelEditBounds
public import SingletonTransfer.Regularity.RandomCellSplitEdits

/-! Kernel checks for exact edits, slicing and actual label-fiber bounds. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Phase19RobustnessChecks

open Regularity
open scoped BigOperators symmDiff

-- A single deleted edge changes the density on a two-point test by exactly 1/2.
example : |relativeDensity ({0, 1} : Finset (Fin 4)) {0, 1} -
    relativeDensity ({0} : Finset (Fin 4)) {0, 1}| = 1 / 2 := by
  norm_num [relativeDensity]

-- Edits outside the ambient test have no local cost.
example : (((({0, 1} : Finset (Fin 4)) ∆ {0, 2}) ∩ {0}).card : ℝ) = 0 := by
  norm_num [Finset.symmDiff_def]

-- The threshold loss is attained: one edge among four points is 1/2-regular
-- at target zero on all tests of size at least two.
example : RegularOn ({0} : Finset (Fin 4)) Finset.univ (fun _ => True) 0 (1 / 2) := by
  have h : RegularOn (∅ : Finset (Fin 4)) Finset.univ (fun _ => True) 0 0 := by
    intro B _ _ _
    simp [relativeDensity]
  apply h.edit (η := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [Finset.symmDiff_def]
  · norm_num

-- Target displacement and genuine edge edits are charged separately.
example : RegularOn ({0} : Finset (Fin 16)) Finset.univ
    (fun _ => True) (1 / 4) (1 / 2) := by
  have h : RegularOn (∅ : Finset (Fin 16)) Finset.univ (fun _ => True) 0 0 := by
    intro B _ _ _
    simp [relativeDensity]
  apply h.edit_density (η := 1 / 16) (σ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  · norm_num [Finset.symmDiff_def]
  · norm_num
  · norm_num

-- Empty ambient sets are covered without division by their cardinality.
example : RegularOn (Finset.univ : Finset (Fin 4)) ∅ (fun _ => True) 0 (1 / 2) := by
  have h : RegularOn (∅ : Finset (Fin 4)) ∅ (fun _ => True) 0 0 := by
    intro B _ hB _
    have hB0 : B = ∅ := Finset.subset_empty.mp hB
    simp [hB0, relativeDensity]
  exact h.edit (η := 0) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by norm_num)

example : DiscrepancyOn ({0} : Finset (Fin 4)) Finset.univ
    (fun _ => True) 0 (1 / 4) := by
  have h : DiscrepancyOn (∅ : Finset (Fin 4)) Finset.univ (fun _ => True) 0 0 := by
    intro B _ _
    simp [discrepancy]
  simpa only [zero_add] using h.edit (η := 1 / 4)
    (by norm_num [Finset.symmDiff_def])

section AbstractSlicing

variable {X : Type*} [DecidableEq X] {E Ω Ω' : Finset X}
    {test : Finset X → Prop} {d : ℝ}

-- A half-size restriction doubles the prescribed-density error.
example (h : RegularOn E Ω test d (1 / 100)) (hsub : Ω' ⊆ Ω)
    (hsize : (1 / 2 : ℝ) * Ω.card ≤ Ω'.card) :
    RegularOn E Ω' test d (1 / 50) := by
  convert h.slice hsub (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hsize using 1
  norm_num

-- Recentering at the actual sliced density costs one further error allowance.
example (h : RegularOn E Ω test d (1 / 100)) (hsub : Ω' ⊆ Ω)
    (hsize : (1 / 2 : ℝ) * Ω.card ≤ Ω'.card) (htest : test Ω') :
    RegularOn E Ω' test (relativeDensity E Ω') (1 / 25) := by
  convert h.slice_at_density hsub (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hsize htest (by norm_num) using 1
  norm_num

-- The standard max bound recovers 1/50 even after recentering on a half slice.
example (h : RegularOn E Ω test d (1 / 100)) (hsub : Ω' ⊆ Ω)
    (hsize : (1 / 2 : ℝ) * Ω.card ≤ Ω'.card) (htest : test Ω') :
    RegularOn E Ω' test (relativeDensity E Ω') (1 / 50) := by
  convert h.slice_at_density_max hsub (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    hsize htest (by norm_num) using 1
  norm_num

-- Ambient edits use the intersection with the old ambient as an actual test.
example (h : DiscrepancyOn E Ω test d (1 / 100)) (hd : d ∈ Set.Icc 0 1)
    (hclosed : ∀ B, test B → test (B ∩ Ω))
    (hbudget : (1 / 100 : ℝ) * Ω.card + (Ω' \ Ω).card ≤ (1 / 50 : ℝ) * Ω'.card) :
    DiscrepancyOn E Ω' test d (1 / 50) :=
  h.edit_ambient hd hclosed hbudget

end AbstractSlicing

section Labels

variable {X C : Type*} [Fintype X] [DecidableEq X]

-- The same edited set bounds every fibre, even without a finite colour type.
example (f g : X → C) (Ω : Finset X) (c : C) :
    ((labelCell f c ∆ labelCell g c) ∩ Ω).card ≤ (changedLabels f g ∩ Ω).card :=
  Finset.card_le_card (labelCell_symmDiff_inter_subset_changedLabels f g c Ω)

-- An edit is counted twice across all colours, not once for every colour.
example [Fintype C] (f g : X → C) (Ω : Finset X) :
    ∑ c, ((labelCell f c ∆ labelCell g c) ∩ Ω).card =
      2 * (changedLabels f g ∩ Ω).card :=
  sum_labelCell_symmDiff_card f g Ω

-- The uniform error budget does not grow with the number of colours.
example (f g : X → C) (Ω : Finset X) (test : Finset X → Prop) (d : C → ℝ)
    (h : ∀ c, RegularOn (labelCell f c) Ω test (d c) (1 / 100))
    (hedit : ((changedLabels f g ∩ Ω).card : ℝ) ≤ (1 / 10000 : ℝ) * Ω.card) :
    ∀ c, RegularOn (labelCell g c) Ω test (d c) (1 / 50) :=
  regularOn_all_labels_edit h (by norm_num) (by norm_num) (by norm_num) hedit
    (by norm_num)

-- Unchanged labels have zero edit cost, including unused colours.
example (f : X → C) (Ω : Finset X) (c : C) :
    |relativeDensity (labelCell f c) Ω - relativeDensity (labelCell f c) Ω| ≤ 0 :=
  labelCell_density_edit_le (by norm_num) (by simp) c

end Labels

section AmbientCells

open Regularity.RandomSplit

variable {X : Type*} [DecidableEq X] {q : ℕ}

example (E B : Finset X) (f g : E → Fin q) (c : Fin q) :
    |((cell E f c ∩ B).card : ℝ) - (cell E g c ∩ B).card| ≤
      (Finset.univ.filter fun x : E => f x ≠ g x).card :=
  abs_cell_inter_card_sub_le E B f g c

example (E : Finset X) (f g : E → Fin q) (c : Fin q) :
    (cell E f c ∆ cell E g c).card ≤
      (Finset.univ.filter fun x : E => f x ≠ g x).card :=
  cell_symmDiff_card_le E f g c

end AmbientCells

end SingletonTransfer.Phase19RobustnessChecks
