module

public import SingletonTransfer.Regularity.CoarseColourRebalance

/-!
# Rebalancing with actual exceptional fine cells

Only the designated good fine cells require source regularity and
concentration. All other points retain their original colours. Every
coarse test pays the good-cell discrepancy and rounding costs, plus the
actual number of bad points in its coarse cell. No density-shift cost is
charged on the bad cells.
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
/-- Good fine cells are actually rebalanced, while bad cells retain the
original colours. Their complete actual mass bounds their discrepancy.
All conclusions concern the same glued global colouring. -/
theorem exists_exceptional_coarse_colour_rebalance_counts
    (coarse : X → A) (fine : X → B) (parent : B → A)
    (hrefine : ∀ x, coarse x = parent (fine x)) (good : Finset B)
    (f : X → Fin c) (p : A → Fin c → ℝ)
    (hp : ∀ α, Palette.IsProbabilityWeight (p α))
    (testFine : B → Finset X → Prop) (testCoarse : A → Finset X → Prop)
    (T : B → Finset (Finset X))
    (hcover : ∀ β, β ∈ good → ∀ S,
      testFine β S → S ⊆ labelCell fine β → S ∈ T β)
    (hinter : ∀ α S, testCoarse α S → S ⊆ labelCell coarse α →
      ∀ β, β ∈ good → parent β = α → testFine β (S ∩ labelCell fine β))
    {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ)
    (hreg : ∀ β, β ∈ good → ∀ j,
      RegularOn (labelCell f j) (labelCell fine β) (testFine β)
        (relativeDensity (labelCell f j) (labelCell fine β)) δ)
    (hfailure : ∀ β, β ∈ good → ∀ i,
      (labelCell f i ∩ labelCell fine β).Nonempty →
        2 * (c : ℝ) * ((T β).card + 1) *
          Real.exp (-2 * (θ * (labelCell fine β).card) ^ 2 /
            (labelCell f i ∩ labelCell fine β).card) < 1) :
    ∃ g : X → Fin c,
      (∀ x, fine x ∉ good → g x = f x) ∧
      (∀ β, β ∈ good → ∀ j,
        |(((labelCell fine β).filter (fun x => g x = j)).card : ℝ) -
          p (parent β) j * (labelCell fine β).card| ≤ 1) ∧
      (∀ β, β ∈ good → ∀ j, p (parent β) j = 0 →
        (labelCell fine β).filter (fun x => g x = j) = ∅) ∧
      (∀ α j S, testCoarse α S → S ⊆ labelCell coarse α →
        |discrepancy (labelCell g j) S (p α j)| ≤
          ((c : ℝ) * ((c : ℝ) + 1) * θ + (c : ℝ) * δ) * (labelCell coarse α).card +
            (Finset.univ.filter (fun β => parent β = α ∧ β ∈ good)).card +
              ((labelCell coarse α).filter (fun x => fine x ∉ good)).card) ∧
      ((changedLabels f g).card : ℝ) ≤
        (1 / 2 : ℝ) * (∑ x, ∑ j,
          |relativeDensity (labelCell f j) (labelCell fine (fine x)) - p (coarse x) j|) +
            (c / 2 : ℝ) * Fintype.card B := by
  let K : ℝ := (c : ℝ) * ((c : ℝ) + 1) * θ + (c : ℝ) * δ
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hex (β : B) : ∃ χ : labelCell fine β → Fin c,
      (β ∉ good → ∀ x, χ x = f x.val) ∧
      (β ∈ good → ∀ j,
        |((RandomSplit.cell (labelCell fine β) χ j).card : ℝ) -
          p (parent β) j * (labelCell fine β).card| ≤ 1) ∧
      (β ∈ good → ∀ j, p (parent β) j = 0 →
        RandomSplit.cell (labelCell fine β) χ j = ∅) ∧
      ((changedLabels (fun x : labelCell fine β => f x.val) χ).card : ℝ) ≤
        ((labelCell fine β).card / 2 : ℝ) *
          (∑ j, |relativeDensity (labelCell f j) (labelCell fine β) - p (parent β) j|) +
            (c / 2 : ℝ) ∧
      (∀ j S, S ⊆ labelCell fine β → (β ∈ good → testFine β S) →
        |discrepancy (RandomSplit.cell (labelCell fine β) χ j) S (p (parent β) j)| ≤
          K * (labelCell fine β).card +
            if β ∈ good then (1 : ℝ) else (labelCell fine β).card) := by
    by_cases hβ : β ∈ good
    · have hsource (j : Fin c) :
          RegularOn (RandomSplit.cell (labelCell fine β) (fun x => f x.val) j)
            (labelCell fine β) (testFine β)
            (relativeDensity (RandomSplit.cell (labelCell fine β) (fun x => f x.val) j)
              (labelCell fine β)) δ := by
        simpa only [cell_restrict_labels, relativeDensity, Finset.inter_assoc,
          Finset.inter_self] using (regularOn_inter_ambient_iff.mpr (hreg β hβ j))
      have hfail (j : Fin c)
          (hj : (labelCell (fun x : labelCell fine β => f x.val) j).Nonempty) :
          2 * (c : ℝ) * ((T β).card + 1) *
            Real.exp (-2 * (θ * (labelCell fine β).card) ^ 2 /
              (labelCell (fun x : labelCell fine β => f x.val) j).card) < 1 := by
        have hcard : (labelCell (fun x : labelCell fine β => f x.val) j).card =
            (labelCell f j ∩ labelCell fine β).card := by
          rw [← RandomSplit.card_cell_labelCell, cell_restrict_labels]
        rw [hcard]
        exact hfailure β hβ j (Finset.card_pos.mp (hcard ▸ hj.card_pos))
      obtain ⟨χ, hsize, hzero, hedit, hdisc⟩ :=
        RandomSplit.exists_density_colour_rebalance_counts (labelCell fine β)
          (fun x => f x.val) (p (parent β)) (hp (parent β)) (T β)
          (hcover β hβ) hθ hδ hsource hfail
      refine ⟨χ, fun hn => False.elim (hn hβ), fun _ => hsize, fun _ => hzero, ?_, ?_⟩
      · simpa only [cell_restrict_labels, relativeDensity, Finset.inter_assoc,
          Finset.inter_self] using hedit
      · intro j S hS htest
        simpa only [K, ite_eq_left hβ] using hdisc j S (htest hβ) hS
    · refine ⟨(fun x => f x.val), fun _ _ => rfl,
        fun h => False.elim (hβ h), fun h => False.elim (hβ h), ?_, ?_⟩
      · simp only [changedLabels_self, Finset.card_empty, Nat.cast_zero]
        positivity
      · intro j S hS _
        rw [ite_eq_right hβ]
        have hbound := abs_discrepancy_le_card
          (RandomSplit.cell (labelCell fine β) (fun x => f x.val) j) S
          ⟨(hp (parent β)).1 j, (hp (parent β)).le_one j⟩
        have hcard : (S.card : ℝ) ≤ (labelCell fine β).card := by
          exact_mod_cast Finset.card_le_card hS
        exact (hbound.trans hcard).trans
          (le_add_of_nonneg_left (mul_nonneg hK (Nat.cast_nonneg _)))
  choose χ hkeep hsize hzero hedit hdisc using hex
  let g := glueFiberLabels fine χ
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hkeep (fine x) hx ⟨x, (mem_labelCell fine (fine x) x).mpr rfl⟩
  · intro β hβ j
    simpa only [g, filter_glueFiberLabels] using hsize β hβ j
  · intro β hβ j hj
    simpa only [g, filter_glueFiberLabels] using hzero β hβ j hj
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
    have hgoodcard : (∑ β ∈ J, if β ∈ good then (1 : ℝ) else 0) =
        (Finset.univ.filter (fun β => parent β = α ∧ β ∈ good)).card := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      apply congrArg (fun S : Finset B => (S.card : ℝ))
      ext β
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
    have hbadcard : (∑ β ∈ J, if β ∈ good then (0 : ℝ) else (labelCell fine β).card) =
        ((labelCell coarse α).filter (fun x => fine x ∉ good)).card := by
      have hs := sum_card_mul_label_cells fine
        (fun β => if parent β = α ∧ β ∉ good then (1 : ℝ) else 0)
      have hleft : (∑ β ∈ J, if β ∈ good then (0 : ℝ) else (labelCell fine β).card) =
          ∑ β, (labelCell fine β).card *
            (if parent β = α ∧ β ∉ good then (1 : ℝ) else 0) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro β _
        by_cases hpa : parent β = α <;> by_cases hg : β ∈ good <;> simp [hpa, hg]
      rw [hleft, hs]
      have heq : (Finset.univ.filter (fun x => parent (fine x) = α ∧ fine x ∉ good)) =
          (labelCell coarse α).filter (fun x => fine x ∉ good) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_labelCell, hrefine]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, heq]
    have hround : (∑ β ∈ J, if β ∈ good then (1 : ℝ) else (labelCell fine β).card) =
        (Finset.univ.filter (fun β => parent β = α ∧ β ∈ good)).card +
          ((labelCell coarse α).filter (fun x => fine x ∉ good)).card := by
      have heq (β : B) : (if β ∈ good then (1 : ℝ) else (labelCell fine β).card) =
          (if β ∈ good then (1 : ℝ) else 0) +
            (if β ∈ good then (0 : ℝ) else (labelCell fine β).card) := by
        by_cases hβ : β ∈ good <;> simp [hβ]
      simp_rw [heq]
      rw [Finset.sum_add_distrib, hgoodcard, hbadcard]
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
      _ ≤ ∑ β ∈ J, (K * (labelCell fine β).card +
          if β ∈ good then (1 : ℝ) else (labelCell fine β).card) := by
        apply Finset.sum_le_sum
        intro β hβ
        have hpβ : parent β = α := (Finset.mem_filter.mp hβ).2
        have hd := hdisc β j (S ∩ labelCell fine β) Finset.inter_subset_right
          (fun hg => hinter α S hS hSΩ β hg hpβ)
        have heq : (labelCell g j ∩ labelCell fine β) ∩ (S ∩ labelCell fine β) =
            labelCell g j ∩ (S ∩ labelCell fine β) := by
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.inter_subset_right]
        rw [cell_glued_labels, hpβ] at hd
        change |discrepancy (labelCell g j ∩ labelCell fine β)
          (S ∩ labelCell fine β) (p α j)| ≤ _ at hd
        simpa only [discrepancy, heq] using hd
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcard, hround]
        exact (add_assoc _ _ _).symm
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
            (c / 2 : ℝ)) := Finset.sum_le_sum fun β _ => hedit β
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

