module

public import SingletonTransfer.Regularity.RegularizeLabels
public import SingletonTransfer.Regularity.SmallCellBudgets
public import SingletonTransfer.Regularity.LabelEditBounds

/-!
# Completing coarse regularity by recolouring small cells

Keep the supplied colouring on every sufficiently large actual label cell.
Make each other cell monochromatic. This preserves all regularity already
proved on the large cells and costs at most label-count times the size
threshold, without a lower volume assumption on the original partition.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} {C : Type w} [Fintype X]

/-- Keep large cells and give all smaller cells one fixed colour. -/
def collapseSmallLabelCells (p : X → A) (g : X → C) (c₀ : C) (τ : ℝ) (x : X) : C :=
  if τ ≤ ((labelCell p (p x)).card : ℝ) then g x else c₀

theorem collapseSmallLabelCells_eq_on_large
    (p : X → A) (g : X → C) (c₀ : C) (τ : ℝ) {a : A}
    (ha : τ ≤ ((labelCell p a).card : ℝ)) {x : X} (hx : x ∈ labelCell p a) :
    collapseSmallLabelCells p g c₀ τ x = g x := by
  simp only [collapseSmallLabelCells, (mem_labelCell p a x).mp hx, ha, ite_true]

theorem collapseSmallLabelCells_eq_on_small
    (p : X → A) (g : X → C) (c₀ : C) (τ : ℝ) {a : A}
    (ha : ¬ τ ≤ ((labelCell p a).card : ℝ)) {x : X} (hx : x ∈ labelCell p a) :
    collapseSmallLabelCells p g c₀ τ x = c₀ := by
  simp only [collapseSmallLabelCells, (mem_labelCell p a x).mp hx, ha, ite_false]

/-- Regularity on large cells and monochromaticity on small cells give
regularity on every actual cell, at its own resulting density. -/
theorem regularOn_collapseSmallLabelCells
    (p : X → A) (g : X → C) (c₀ : C) (τ : ℝ)
    (test : A → Finset X → Prop) {γ : ℝ} (hγ : 0 < γ)
    (hreg : ∀ a, τ ≤ ((labelCell p a).card : ℝ) →
      (labelCell p a).Nonempty → ∀ c,
      RegularOn (labelCell g c) (labelCell p a) (test a)
        (relativeDensity (labelCell g c) (labelCell p a)) γ) (a : A) (c : C) :
    RegularOn (labelCell (collapseSmallLabelCells p g c₀ τ) c)
      (labelCell p a) (test a)
      (relativeDensity (labelCell (collapseSmallLabelCells p g c₀ τ) c)
        (labelCell p a)) γ := by
  by_cases hnonempty : (labelCell p a).Nonempty
  · by_cases hlarge : τ ≤ ((labelCell p a).card : ℝ)
    · exact RegularLabels.regularOn_of_agree
        (fun x hx => collapseSmallLabelCells_eq_on_large p g c₀ τ hlarge hx)
        c (test a) γ (hreg a hlarge hnonempty c)
    · exact RegularLabels.regularOn_of_constant _ c₀
        (fun x hx => collapseSmallLabelCells_eq_on_small p g c₀ τ hlarge hx)
        c (test a) hγ
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hnonempty
    exact RegularLabels.regularOn_of_constant _ c₀
      (by intro x hx; simp only [hempty, Finset.notMem_empty] at hx)
      c (test a) hγ

/-- Every changed point belongs to an actual cell below the threshold. -/
theorem changedLabels_collapseSmallLabelCells_subset
    (p : X → A) (g : X → C) (c₀ : C) (τ : ℝ) :
    changedLabels g (collapseSmallLabelCells p g c₀ τ) ⊆ smallCellAssignments p τ := by
  intro x hx
  have hne := (mem_changedLabels g (collapseSmallLabelCells p g c₀ τ) x).mp hx
  have hnot : ¬ τ ≤ ((labelCell p (p x)).card : ℝ) := by
    intro hlarge
    exact hne (collapseSmallLabelCells_eq_on_large p g c₀ τ hlarge
      ((mem_labelCell p (p x) x).mpr rfl)).symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lt_of_not_ge hnot).le⟩

variable [Fintype A]

theorem card_changedLabels_collapseSmallLabelCells_le
    (p : X → A) (g : X → C) (c₀ : C) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((changedLabels g (collapseSmallLabelCells p g c₀ τ)).card : ℝ) ≤
      Fintype.card A * τ :=
  (Nat.cast_le.mpr (Finset.card_le_card
    (changedLabels_collapseSmallLabelCells_subset p g c₀ τ))).trans
      (card_smallCellAssignments_le p hτ)

variable [DecidableEq X]

/-- The original edits and the small-cell completion are added as actual
point counts. This includes arbitrary colour sets and empty cells. -/
theorem card_changedLabels_collapseSmallLabelCells_from_le
    (p : X → A) (f g : X → C) (c₀ : C) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((changedLabels f (collapseSmallLabelCells p g c₀ τ)).card : ℝ) ≤
      (changedLabels f g).card + Fintype.card A * τ := by
  let h := collapseSmallLabelCells p g c₀ τ
  have hsub : changedLabels f h ⊆ changedLabels f g ∪ changedLabels g h := by
    intro x hx
    by_cases hfg : f x = g x
    · exact Finset.mem_union_right _ ((mem_changedLabels g h x).mpr
        (by simpa only [hfg] using (mem_changedLabels f h x).mp hx))
    · exact Finset.mem_union_left _ ((mem_changedLabels f g x).mpr hfg)
  have hcard : (changedLabels f h).card ≤
      (changedLabels f g).card + (changedLabels g h).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : ((changedLabels f h).card : ℝ) ≤
      (changedLabels f g).card + (changedLabels g h).card := by exact_mod_cast hcard
  exact hcardR.trans (add_le_add le_rfl
    (card_changedLabels_collapseSmallLabelCells_le p g c₀ hτ))

end SingletonTransfer.Regularity

