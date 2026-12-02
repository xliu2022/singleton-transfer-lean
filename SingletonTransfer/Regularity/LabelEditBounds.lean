module

public import SingletonTransfer.Regularity.RegularityEdits
public import SingletonTransfer.Regularity.UniformCells

/-!
# Quantitative bounds for actual label changes

A point whose label changes can affect only its old and new colour fibers.
Each individual fiber therefore pays the same edit budget, independently
of the number of colours. Summed over colours, the symmetric-difference
cost is exactly twice the number of changed points.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators symmDiff

universe u v

attribute [local instance] Classical.propDecidable

variable {X : Type u} {C : Type v} [Fintype X]

/-- The actual finite set of points assigned different labels. -/
def changedLabels (f g : X → C) : Finset X :=
  Finset.univ.filter fun x => f x ≠ g x

@[simp] theorem mem_changedLabels (f g : X → C) (x : X) :
    x ∈ changedLabels f g ↔ f x ≠ g x := by
  simp only [changedLabels, Finset.mem_filter, Finset.mem_univ, true_and]

theorem changedLabels_comm (f g : X → C) : changedLabels f g = changedLabels g f := by
  ext x
  simp only [mem_changedLabels, ne_comm]

@[simp] theorem changedLabels_self (f : X → C) : changedLabels f f = ∅ := by
  ext x
  simp only [mem_changedLabels, ne_self_iff_false, Finset.notMem_empty]

variable [DecidableEq X]

theorem labelCell_symmDiff_subset_changedLabels (f g : X → C) (c : C) :
    labelCell f c ∆ labelCell g c ⊆ changedLabels f g := by
  intro x hx
  apply (mem_changedLabels f g x).mpr
  intro hfg
  have hm : x ∈ labelCell f c ↔ x ∈ labelCell g c := by
    simp only [mem_labelCell, hfg]
  rcases Finset.mem_symmDiff.mp hx with hx | hx
  · exact hx.2 (hm.mp hx.1)
  · exact hx.2 (hm.mpr hx.1)

theorem labelCell_symmDiff_inter_subset_changedLabels (f g : X → C) (c : C)
    (Ω : Finset X) :
    (labelCell f c ∆ labelCell g c) ∩ Ω ⊆ changedLabels f g ∩ Ω := by
  intro x hx
  exact Finset.mem_inter.mpr
    ⟨labelCell_symmDiff_subset_changedLabels f g c (Finset.mem_inter.mp hx).1,
      (Finset.mem_inter.mp hx).2⟩

/-- Every colour inherits the same local count bound. -/
theorem abs_labelCell_inter_card_sub_le (f g : X → C) (c : C) (B : Finset X) :
    |((labelCell f c ∩ B).card : ℝ) - (labelCell g c ∩ B).card| ≤
      (changedLabels f g ∩ B).card := by
  refine (abs_inter_card_sub_le _ _ B).trans ?_
  exact_mod_cast Finset.card_le_card
    (labelCell_symmDiff_inter_subset_changedLabels f g c B)

theorem labelCell_edit_budget {f g : X → C} {Ω : Finset X} {η : ℝ}
    (h : ((changedLabels f g ∩ Ω).card : ℝ) ≤ η * Ω.card) (c : C) :
    (((labelCell f c ∆ labelCell g c) ∩ Ω).card : ℝ) ≤ η * Ω.card := by
  refine le_trans ?_ h
  exact_mod_cast Finset.card_le_card
    (labelCell_symmDiff_inter_subset_changedLabels f g c Ω)

/-- The actual density of each colour moves by at most the edited proportion. -/
theorem labelCell_density_edit_le {f g : X → C} {Ω : Finset X} {η : ℝ}
    (hη : 0 ≤ η) (h : ((changedLabels f g ∩ Ω).card : ℝ) ≤ η * Ω.card) (c : C) :
    |relativeDensity (labelCell f c) Ω - relativeDensity (labelCell g c) Ω| ≤ η := by
  simpa only [div_one] using relativeDensity_edit_le (ε := 1) hη
    (by norm_num) (Finset.Subset.refl Ω) (by simp) (labelCell_edit_budget h c)

theorem DiscrepancyOn.edit_labels {f g : X → C} {c : C} {Ω : Finset X}
    {test : Finset X → Prop} {d θ η : ℝ}
    (h : DiscrepancyOn (labelCell f c) Ω test d θ)
    (hedit : ((changedLabels f g ∩ Ω).card : ℝ) ≤ η * Ω.card) :
    DiscrepancyOn (labelCell g c) Ω test d (θ + η) :=
  h.edit (labelCell_edit_budget hedit c)

theorem DiscrepancyOn.edit_labels_density {f g : X → C} {c : C} {Ω : Finset X}
    {test : Finset X → Prop} {d d' θ η σ : ℝ}
    (h : DiscrepancyOn (labelCell f c) Ω test d θ)
    (hedit : ((changedLabels f g ∩ Ω).card : ℝ) ≤ η * Ω.card)
    (hshift : |d - d'| ≤ σ) :
    DiscrepancyOn (labelCell g c) Ω test d' (θ + η + σ) :=
  h.edit_density (labelCell_edit_budget hedit c) hshift

theorem RegularOn.edit_labels {f g : X → C} {c : C} {Ω : Finset X}
    {test : Finset X → Prop} {d δ ε η : ℝ}
    (h : RegularOn (labelCell f c) Ω test d δ)
    (hδε : δ ≤ ε) (hε : 0 < ε) (hη : 0 ≤ η)
    (hedit : ((changedLabels f g ∩ Ω).card : ℝ) ≤ η * Ω.card)
    (hbudget : δ + η / ε ≤ ε) :
    RegularOn (labelCell g c) Ω test d ε :=
  h.edit hδε hε hη (labelCell_edit_budget hedit c) hbudget

theorem RegularOn.edit_labels_density {f g : X → C} {c : C} {Ω : Finset X}
    {test : Finset X → Prop} {d d' δ ε η σ : ℝ}
    (h : RegularOn (labelCell f c) Ω test d δ)
    (hδε : δ ≤ ε) (hε : 0 < ε) (hη : 0 ≤ η)
    (hedit : ((changedLabels f g ∩ Ω).card : ℝ) ≤ η * Ω.card)
    (hshift : |d - d'| ≤ σ) (hbudget : δ + σ + η / ε ≤ ε) :
    RegularOn (labelCell g c) Ω test d' ε :=
  h.edit_density hδε hε hη (labelCell_edit_budget hedit c) hshift hbudget

/-- Simultaneous control of all colour fibers has no extra colour-count loss. -/
theorem regularOn_all_labels_edit {f g : X → C} {Ω : Finset X}
    {test : Finset X → Prop} {d : C → ℝ} {δ ε η : ℝ}
    (h : ∀ c, RegularOn (labelCell f c) Ω test (d c) δ)
    (hδε : δ ≤ ε) (hε : 0 < ε) (hη : 0 ≤ η)
    (hedit : ((changedLabels f g ∩ Ω).card : ℝ) ≤ η * Ω.card)
    (hbudget : δ + η / ε ≤ ε) :
    ∀ c, RegularOn (labelCell g c) Ω test (d c) ε :=
  fun c => (h c).edit_labels hδε hε hη hedit hbudget

/-- Locally, every changed point is counted once in its old colour and once
in its new colour, and unchanged points contribute nothing. -/
theorem sum_labelCell_symmDiff_card [Fintype C] (f g : X → C) (Ω : Finset X) :
    ∑ c, ((labelCell f c ∆ labelCell g c) ∩ Ω).card =
      2 * (changedLabels f g ∩ Ω).card := by
  classical
  let S := changedLabels f g ∩ Ω
  have hsplit (c : C) : (labelCell f c ∆ labelCell g c) ∩ Ω =
      S.filter (fun x => f x = c) ∪ S.filter (fun x => g x = c) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_symmDiff, mem_labelCell,
      Finset.mem_union, Finset.mem_filter, S, mem_changedLabels]
    aesop
  have hdisj (c : C) : Disjoint (S.filter fun x => f x = c)
      (S.filter fun x => g x = c) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hneq : f x ≠ g x := (mem_changedLabels f g x).mp
      (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).1
    exact hneq ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hcard (c : C) : ((labelCell f c ∆ labelCell g c) ∩ Ω).card =
      (S.filter (fun x => f x = c)).card + (S.filter (fun x => g x = c)).card := by
    rw [hsplit]
    exact Finset.card_union_of_disjoint (hdisj c)
  have hsum (p : X → C) : ∑ c, (S.filter fun x => p x = c).card = S.card := by
    simpa only [Finset.mem_univ, Finset.filter_true] using
      Finset.sum_card_fiberwise_eq_card_filter S Finset.univ p
  simp_rw [hcard]
  rw [Finset.sum_add_distrib, hsum f, hsum g]
  simp only [S, two_mul]

/-- The sum of all colour-size changes is at most twice the actual edit count. -/
theorem sum_abs_labelCell_card_sub_le [Fintype C] (f g : X → C) (Ω : Finset X) :
    ∑ c, |((labelCell f c ∩ Ω).card : ℝ) - (labelCell g c ∩ Ω).card| ≤
      2 * (changedLabels f g ∩ Ω).card := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset C))
    (fun c _ => abs_inter_card_sub_le (labelCell f c) (labelCell g c) Ω)
  have hsum : (∑ c, (((labelCell f c ∆ labelCell g c) ∩ Ω).card : ℝ)) =
      2 * (changedLabels f g ∩ Ω).card := by
    exact_mod_cast sum_labelCell_symmDiff_card f g Ω
  exact h.trans_eq hsum

end SingletonTransfer.Regularity
