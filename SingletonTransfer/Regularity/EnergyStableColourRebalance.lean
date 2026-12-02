module

public import SingletonTransfer.Regularity.CoarseColourRebalance
public import SingletonTransfer.Regularity.DensityChangeRebalanceBudget
public import SingletonTransfer.Regularity.RegularitySlicing

/-!
# Rebalancing colours through an energy-stable refinement

The target on a coarse cell is its actual old colour distribution.  An
unused coarse label receives a fixed default probability distribution, so
all target distributions are defined without discarding empty cells.  On
actual points the targets are exactly the coarse conditional densities.

One simultaneous fine-cell recolouring gives both the coarse regularity
conclusion and the global edit bound.  The energy gaps pay for the actual
density-change part of that bound, while integer rounding is counted once
per fine label.  The random-test error only enters the regularity budget.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} {B : Type w}
  [Fintype X] [DecidableEq X] {c : ℕ}

/-- The old colour distribution inside an actual coarse cell.  The
distribution on an empty cell is concentrated on colour zero. -/
def coarseColourDensityTarget (hc : 0 < c) (coarse : X → A) (f : X → Fin c)
    (a : A) (j : Fin c) : ℝ :=
  if (labelCell coarse a).Nonempty then
    relativeDensity (labelCell f j) (labelCell coarse a)
  else if j = ⟨0, hc⟩ then 1 else 0

/-- A nonempty coarse cell uses its actual old colour densities. -/
theorem coarseColourDensityTarget_eq_density_of_nonempty
    (hc : 0 < c) (coarse : X → A) (f : X → Fin c) (a : A)
    (ha : (labelCell coarse a).Nonempty) (j : Fin c) :
    coarseColourDensityTarget hc coarse f a j =
      relativeDensity (labelCell f j) (labelCell coarse a) := by
  simp only [coarseColourDensityTarget, ite_eq_left ha]

/-- At an actual point the default branch is impossible. -/
theorem coarseColourDensityTarget_at_point
    (hc : 0 < c) (coarse : X → A) (f : X → Fin c) (x : X) (j : Fin c) :
    coarseColourDensityTarget hc coarse f (coarse x) j =
      relativeDensity (labelCell f j) (labelCell coarse (coarse x)) :=
  coarseColourDensityTarget_eq_density_of_nonempty hc coarse f (coarse x)
    ⟨x, (mem_labelCell coarse (coarse x) x).mpr rfl⟩ j

/-- Actual colour fibres partition every nonempty coarse cell; together
with the explicit default this makes every target a probability weight. -/
theorem coarseColourDensityTarget_isProbabilityWeight
    (hc : 0 < c) (coarse : X → A) (f : X → Fin c) (a : A) :
    Palette.IsProbabilityWeight (coarseColourDensityTarget hc coarse f a) := by
  classical
  by_cases ha : (labelCell coarse a).Nonempty
  · constructor
    · intro j
      rw [coarseColourDensityTarget_eq_density_of_nonempty hc coarse f a ha]
      exact relativeDensity_nonneg _ _
    · have hsum : ∑ j, (labelCell f j ∩ labelCell coarse a).card =
          (labelCell coarse a).card := by
        simpa only [Finset.inter_comm] using
          sum_card_inter_labelCell (labelCell coarse a) f
      simp only [coarseColourDensityTarget, ite_eq_left ha, relativeDensity]
      rw [← Finset.sum_div, ← Nat.cast_sum, hsum]
      exact div_self (Nat.cast_ne_zero.mpr ha.card_pos.ne')
  · constructor
    · intro j
      simp only [coarseColourDensityTarget, ite_eq_right ha]
      split_ifs <;> norm_num
    · simp [coarseColourDensityTarget, ha]

variable [Nonempty X] [Fintype A] [Fintype B]

/-- One actual recolouring is regular on every nonempty coarse cell at
the old coarse colour density, with a global edit bound supplied by the
actual coarse/fine energy gaps.  Target probability weights are constructed
from the old colouring rather than assumed. -/
theorem exists_energy_stable_colour_rebalance_regular
    (coarse : X → A) (fine : X → B) (parent : B → A)
    (hrefine : ∀ x, coarse x = parent (fine x))
    (f : X → Fin c) (hc : 0 < c)
    (testFine : B → Finset X → Prop) (testCoarse : A → Finset X → Prop)
    (T : B → Finset (Finset X))
    (hcover : ∀ β S, testFine β S → S ⊆ labelCell fine β → S ∈ T β)
    (hinter : ∀ α S, testCoarse α S → S ⊆ labelCell coarse α →
      ∀ β, parent β = α → testFine β (S ∩ labelCell fine β))
    {θ δ γ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hγ : 0 < γ)
    (hreg : ∀ β j, RegularOn (labelCell f j) (labelCell fine β) (testFine β)
      (relativeDensity (labelCell f j) (labelCell fine β)) δ)
    (hfailure : ∀ β i, (labelCell f i ∩ labelCell fine β).Nonempty →
      2 * (c : ℝ) * ((T β).card + 1) *
        Real.exp (-2 * (θ * (labelCell fine β).card) ^ 2 /
          (labelCell f i ∩ labelCell fine β).card) < 1)
    (ε : Fin c → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hgap : ∀ j,
      partitionEnergy (uniformWeight X) fine (indicator (labelCell f j)) -
        partitionEnergy (uniformWeight X) coarse (indicator (labelCell f j)) ≤ (ε j) ^ 2)
    (hbudget : ∀ α, (labelCell coarse α).Nonempty →
      ((c : ℝ) * ((c : ℝ) + 1) * θ + (c : ℝ) * δ) * (labelCell coarse α).card +
        (Finset.univ.filter (fun β => parent β = α)).card ≤
          γ ^ 2 * (labelCell coarse α).card) :
    ∃ g : X → Fin c,
      (∀ α, (labelCell coarse α).Nonempty → ∀ j,
        RegularOn (labelCell g j) (labelCell coarse α) (testCoarse α)
          (relativeDensity (labelCell f j) (labelCell coarse α)) γ) ∧
      ((changedLabels f g).card : ℝ) ≤
        (Fintype.card X : ℝ) / 2 * (∑ j, ε j) + (c / 2 : ℝ) * Fintype.card B := by
  obtain ⟨g, _hsize, _hzero, hdisc, hedit⟩ :=
    exists_coarse_colour_rebalance_counts coarse fine parent hrefine f
      (coarseColourDensityTarget hc coarse f)
      (coarseColourDensityTarget_isProbabilityWeight hc coarse f)
      testFine testCoarse T hcover hinter hθ hδ hreg hfailure
  have hpq : coarse.FactorsThrough fine := by
    intro x y hxy
    rw [hrefine x, hrefine y, hxy]
  have hdensity := sum_colour_density_change_le_of_gaps coarse fine f hpq ε hε hgap
  refine ⟨g, ?_, ?_⟩
  · intro α hα j
    have hdisc' : DiscrepancyOn (labelCell g j) (labelCell coarse α) (testCoarse α)
        (coarseColourDensityTarget hc coarse f α j) (γ ^ 2) := by
      intro S hS hSΩ
      exact (hdisc α j S hS hSΩ).trans (hbudget α hα)
    have hnew := DiscrepancyOn.regularOn (δ := γ) hdisc' hα hγ
    simpa only [coarseColourDensityTarget_eq_density_of_nonempty hc coarse f α hα]
      using hnew
  · have hedit' : ((changedLabels f g).card : ℝ) ≤
        (1 / 2 : ℝ) * (∑ x, ∑ j,
          |relativeDensity (labelCell f j) (labelCell fine (fine x)) -
            relativeDensity (labelCell f j) (labelCell coarse (coarse x))|) +
              (c / 2 : ℝ) * Fintype.card B := by
      simpa only [coarseColourDensityTarget_at_point] using hedit
    calc
      _ ≤ _ := hedit'
      _ ≤ (1 / 2 : ℝ) * ((∑ j, ε j) * Fintype.card X) +
          (c / 2 : ℝ) * Fintype.card B :=
        add_le_add (mul_le_mul_of_nonneg_left hdensity
          (show (0 : ℝ) ≤ 1 / 2 by norm_num)) le_rfl
      _ = _ := by ring

/-- If each coarse cell is itself an admissible test and `γ ≤ 1`, the
same recolouring is regular at its new actual colour densities with error
`2 * γ`.  Recentring changes no labels and preserves the global edit bound. -/
theorem exists_energy_stable_colour_rebalance_regular_actual
    (coarse : X → A) (fine : X → B) (parent : B → A)
    (hrefine : ∀ x, coarse x = parent (fine x))
    (f : X → Fin c) (hc : 0 < c)
    (testFine : B → Finset X → Prop) (testCoarse : A → Finset X → Prop)
    (T : B → Finset (Finset X))
    (hcover : ∀ β S, testFine β S → S ⊆ labelCell fine β → S ∈ T β)
    (hinter : ∀ α S, testCoarse α S → S ⊆ labelCell coarse α →
      ∀ β, parent β = α → testFine β (S ∩ labelCell fine β))
    {θ δ γ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (htest : ∀ α, (labelCell coarse α).Nonempty → testCoarse α (labelCell coarse α))
    (hreg : ∀ β j, RegularOn (labelCell f j) (labelCell fine β) (testFine β)
      (relativeDensity (labelCell f j) (labelCell fine β)) δ)
    (hfailure : ∀ β i, (labelCell f i ∩ labelCell fine β).Nonempty →
      2 * (c : ℝ) * ((T β).card + 1) *
        Real.exp (-2 * (θ * (labelCell fine β).card) ^ 2 /
          (labelCell f i ∩ labelCell fine β).card) < 1)
    (ε : Fin c → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hgap : ∀ j,
      partitionEnergy (uniformWeight X) fine (indicator (labelCell f j)) -
        partitionEnergy (uniformWeight X) coarse (indicator (labelCell f j)) ≤ (ε j) ^ 2)
    (hbudget : ∀ α, (labelCell coarse α).Nonempty →
      ((c : ℝ) * ((c : ℝ) + 1) * θ + (c : ℝ) * δ) * (labelCell coarse α).card +
        (Finset.univ.filter (fun β => parent β = α)).card ≤
          γ ^ 2 * (labelCell coarse α).card) :
    ∃ g : X → Fin c,
      (∀ α, (labelCell coarse α).Nonempty → ∀ j,
        RegularOn (labelCell g j) (labelCell coarse α) (testCoarse α)
          (relativeDensity (labelCell g j) (labelCell coarse α)) (2 * γ)) ∧
      ((changedLabels f g).card : ℝ) ≤
        (Fintype.card X : ℝ) / 2 * (∑ j, ε j) + (c / 2 : ℝ) * Fintype.card B := by
  obtain ⟨g, hregular, hedit⟩ := exists_energy_stable_colour_rebalance_regular
    coarse fine parent hrefine f hc testFine testCoarse T hcover hinter
    hθ hδ hγ hreg hfailure ε hε hgap hbudget
  exact ⟨g, fun α hα j => (hregular α hα j).recenter (htest α hα) hγ.le hγ1, hedit⟩

end SingletonTransfer.Regularity
