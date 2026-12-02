module

public import SingletonTransfer.Regularity.DensityColourRebalance
public import SingletonTransfer.Regularity.DisjointCellRegularity

/-!
# One actual recolouring from fine-cell rebalancing

Each fine label fiber is rebalanced toward the probability vector attached
to its parent coarse label. Gluing the chosen subtype colourings produces
one global colouring. Its coarse discrepancy is the sum of the actual
fine-cell discrepancies; integer rounding contributes one count per fine
label above the coarse label. Its actual edit cost is half the pointwise
sum of the fine-to-target density changes, plus the independent rounding
cost. Empty fibers require neither regularity mass nor concentration.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} {B : Type w}
  [Fintype X] [DecidableEq X] [Fintype A] [Fintype B] {c : ℕ}

private theorem cell_restrict_labels (Ω : Finset X) (f : X → Fin c) (j : Fin c) :
    RandomSplit.cell Ω (fun x => f x.val) j = labelCell f j ∩ Ω := by
  ext x
  simp only [RandomSplit.mem_cell, Finset.mem_inter, mem_labelCell, exists_prop]
  exact and_comm

omit [Fintype B] in
private theorem cell_glued_labels (fine : X → B)
    (χ : ∀ β, labelCell fine β → Fin c) (β : B) (j : Fin c) :
    RandomSplit.cell (labelCell fine β) (χ β) j =
      labelCell (glueFiberLabels fine χ) j ∩ labelCell fine β := by
  rw [← filter_glueFiberLabels]
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, mem_labelCell]
  exact and_comm

omit [Fintype B] in
private theorem card_edits_glued_labels (fine : X → B) (f : X → Fin c)
    (χ : ∀ β, labelCell fine β → Fin c) (β : B) :
    (changedLabels (fun x : labelCell fine β => f x.val) (χ β)).card =
      (changedLabels f (glueFiberLabels fine χ) ∩ labelCell fine β).card := by
  have hmap : (changedLabels (fun x : labelCell fine β => f x.val) (χ β)).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
        changedLabels f (glueFiberLabels fine χ) ∩ labelCell fine β := by
    ext x
    simp only [Finset.mem_map, mem_changedLabels, Function.Embedding.coeFn_mk,
      Finset.mem_inter]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, y.property⟩
      simpa only [glueFiberLabels_eq] using hy
    · rintro ⟨hx, hβ⟩
      refine ⟨⟨x, hβ⟩, ?_, rfl⟩
      simpa only [glueFiberLabels_eq fine χ β ⟨x, hβ⟩] using hx
  rw [← hmap, Finset.card_map]

omit [DecidableEq X] in
private theorem sum_card_mul_label_cells (fine : X → B) (w : B → ℝ) :
    (∑ β, (labelCell fine β).card * w β) = ∑ x, w (fine x) := by
  simpa only [labelCell, Finset.sum_const, nsmul_eq_mul] using
    Finset.sum_fiberwise' (Finset.univ : Finset X) fine w

private theorem sum_card_inter_label_cells (E : Finset X) (fine : X → B) :
    (∑ β, (E ∩ labelCell fine β).card) = E.card := by
  have heq (β : B) : E ∩ labelCell fine β = E.filter (fun x => fine x = β) := by
    ext x
    simp only [Finset.mem_inter, mem_labelCell, Finset.mem_filter]
  simp_rw [heq]
  simpa only [Finset.mem_univ, Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter E Finset.univ fine

omit [Fintype A] in
private theorem biUnion_parent_label_cells
    (coarse : X → A) (fine : X → B) (parent : B → A)
    (hrefine : ∀ x, coarse x = parent (fine x)) (α : A) :
    (Finset.univ.filter (fun β => parent β = α)).biUnion (labelCell fine) =
      labelCell coarse α := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_labelCell]
  constructor
  · rintro ⟨β, hβ, hx⟩
    rw [hrefine x, hx, hβ]
  · intro hx
    exact ⟨fine x, (hrefine x).symm.trans hx, rfl⟩

omit [DecidableEq X] [Fintype B] in
private theorem label_cells_disjoint (fine : X → B) {β β' : B} (h : β ≠ β') :
    Disjoint (labelCell fine β) (labelCell fine β') := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  exact h (((mem_labelCell fine β x).mp hx).symm.trans
    ((mem_labelCell fine β' x).mp hx'))

omit [Fintype A] in
/-- Rebalance every actual fine fiber and glue the results into one global
colouring. Coarse test discrepancy retains the raw integer rounding cost;
no fine-cell volume is divided out. The edit bound has no random-test term. -/
theorem exists_coarse_colour_rebalance_counts
    (coarse : X → A) (fine : X → B) (parent : B → A)
    (hrefine : ∀ x, coarse x = parent (fine x))
    (f : X → Fin c) (p : A → Fin c → ℝ)
    (hp : ∀ α, Palette.IsProbabilityWeight (p α))
    (testFine : B → Finset X → Prop) (testCoarse : A → Finset X → Prop)
    (T : B → Finset (Finset X))
    (hcover : ∀ β S, testFine β S → S ⊆ labelCell fine β → S ∈ T β)
    (hinter : ∀ α S, testCoarse α S → S ⊆ labelCell coarse α →
      ∀ β, parent β = α → testFine β (S ∩ labelCell fine β))
    {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ)
    (hreg : ∀ β j, RegularOn (labelCell f j) (labelCell fine β) (testFine β)
      (relativeDensity (labelCell f j) (labelCell fine β)) δ)
    (hfailure : ∀ β i, (labelCell f i ∩ labelCell fine β).Nonempty →
      2 * (c : ℝ) * ((T β).card + 1) *
        Real.exp (-2 * (θ * (labelCell fine β).card) ^ 2 /
          (labelCell f i ∩ labelCell fine β).card) < 1) :
    ∃ g : X → Fin c,
      (∀ β j, |(((labelCell fine β).filter (fun x => g x = j)).card : ℝ) -
        p (parent β) j * (labelCell fine β).card| ≤ 1) ∧
      (∀ β j, p (parent β) j = 0 →
        (labelCell fine β).filter (fun x => g x = j) = ∅) ∧
      (∀ α j S, testCoarse α S → S ⊆ labelCell coarse α →
        |discrepancy (labelCell g j) S (p α j)| ≤
          ((c : ℝ) * ((c : ℝ) + 1) * θ + (c : ℝ) * δ) * (labelCell coarse α).card +
            (Finset.univ.filter (fun β => parent β = α)).card) ∧
      ((changedLabels f g).card : ℝ) ≤
        (1 / 2 : ℝ) * (∑ x, ∑ j,
          |relativeDensity (labelCell f j) (labelCell fine (fine x)) - p (coarse x) j|) +
            (c / 2 : ℝ) * Fintype.card B := by
  have hlocal (β : B) := RandomSplit.exists_density_colour_rebalance_counts
    (labelCell fine β) (fun x => f x.val) (p (parent β)) (hp (parent β)) (T β)
    (hcover β) hθ hδ
  have hsource (β : B) (j : Fin c) :
      RegularOn (RandomSplit.cell (labelCell fine β) (fun x => f x.val) j)
        (labelCell fine β) (testFine β)
        (relativeDensity (RandomSplit.cell (labelCell fine β) (fun x => f x.val) j)
          (labelCell fine β)) δ := by
    simpa only [cell_restrict_labels, relativeDensity, Finset.inter_assoc,
      Finset.inter_self] using (regularOn_inter_ambient_iff.mpr (hreg β j))
  have hfail (β : B) (j : Fin c)
      (hj : (labelCell (fun x : labelCell fine β => f x.val) j).Nonempty) :
      2 * (c : ℝ) * ((T β).card + 1) *
        Real.exp (-2 * (θ * (labelCell fine β).card) ^ 2 /
          (labelCell (fun x : labelCell fine β => f x.val) j).card) < 1 := by
    have hcard : (labelCell (fun x : labelCell fine β => f x.val) j).card =
        (labelCell f j ∩ labelCell fine β).card := by
      rw [← RandomSplit.card_cell_labelCell, cell_restrict_labels]
    rw [hcard]
    exact hfailure β j (Finset.card_pos.mp (hcard ▸ hj.card_pos))
  choose χ hsize hzero hedit hdisc using fun β => hlocal β (hsource β) (hfail β)
  let g := glueFiberLabels fine χ
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro β j
    simpa only [g, filter_glueFiberLabels] using hsize β j
  · intro β j hj
    simpa only [g, filter_glueFiberLabels] using hzero β j hj
  · intro α j S hS hSΩ
    let J := Finset.univ.filter (fun β => parent β = α)
    have hcoverα : J.biUnion (labelCell fine) = labelCell coarse α :=
      biUnion_parent_label_cells coarse fine parent hrefine α
    have hdisjoint : ∀ β ∈ J, ∀ β' ∈ J, β ≠ β' →
        Disjoint (labelCell fine β) (labelCell fine β') := by
      intro β _ β' _ hne
      exact label_cells_disjoint fine hne
    have hcard : (∑ β ∈ J, ((labelCell fine β).card : ℝ)) =
        (labelCell coarse α).card := by
      have hn := Finset.card_biUnion hdisjoint
      rw [hcoverα] at hn
      exact_mod_cast hn.symm
    have hcoverS : J.biUnion (fun β => S ∩ labelCell fine β) = S := by
      rw [← Finset.inter_biUnion, hcoverα, Finset.inter_eq_left.mpr hSΩ]
    have hsum := discrepancy_biUnion_of_disjoint (labelCell g j) J
      (fun β => S ∩ labelCell fine β) (p α j)
      (fun β hβ β' hβ' hne => (hdisjoint β hβ β' hβ' hne).mono
        Finset.inter_subset_right Finset.inter_subset_right)
    rw [hcoverS] at hsum
    rw [hsum]
    calc
      _ ≤ ∑ β ∈ J, |discrepancy (labelCell g j) (S ∩ labelCell fine β) (p α j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ β ∈ J,
          (((c : ℝ) * ((c : ℝ) + 1) * θ + (c : ℝ) * δ) * (labelCell fine β).card + 1) := by
        apply Finset.sum_le_sum
        intro β hβ
        have hpβ : parent β = α := (Finset.mem_filter.mp hβ).2
        have hd := hdisc β j (S ∩ labelCell fine β)
          (hinter α S hS hSΩ β hpβ) Finset.inter_subset_right
        have heq : (labelCell g j ∩ labelCell fine β) ∩ (S ∩ labelCell fine β) =
            labelCell g j ∩ (S ∩ labelCell fine β) := by
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.inter_subset_right]
        rw [cell_glued_labels, hpβ] at hd
        change |discrepancy (labelCell g j ∩ labelCell fine β)
          (S ∩ labelCell fine β) (p α j)| ≤ _ at hd
        simpa only [discrepancy, heq] using hd
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcard]; simp only
          [Finset.sum_const, nsmul_eq_mul, mul_one, J]
  · have hsumEdits : ((changedLabels f g).card : ℝ) =
        ∑ β, ((changedLabels (fun x : labelCell fine β => f x.val) (χ β)).card : ℝ) := by
      have hnat := sum_card_inter_label_cells (changedLabels f g) fine
      have hnat' : (∑ β, (changedLabels (fun x : labelCell fine β => f x.val) (χ β)).card) =
          (changedLabels f g).card := by
        simpa only [card_edits_glued_labels, g] using hnat
      exact_mod_cast hnat'.symm
    rw [hsumEdits]
    calc
      _ ≤ ∑ β, (((labelCell fine β).card / 2 : ℝ) *
          (∑ j, |relativeDensity (labelCell f j) (labelCell fine β) - p (parent β) j|) +
            (c / 2 : ℝ)) := by
        apply Finset.sum_le_sum
        intro β _
        simpa only [cell_restrict_labels, relativeDensity, Finset.inter_assoc,
          Finset.inter_self] using hedit β
      _ = (1 / 2 : ℝ) * (∑ β, (labelCell fine β).card *
          (∑ j, |relativeDensity (labelCell f j) (labelCell fine β) - p (parent β) j|)) +
            (c / 2 : ℝ) * Fintype.card B := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro β _
          ring
        · ring
      _ = _ := by
        rw [sum_card_mul_label_cells]
        simp only [hrefine]

end SingletonTransfer.Regularity
