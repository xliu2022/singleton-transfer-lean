module

public import SingletonTransfer.Regularity.EnergyStableColourRebalance
public import SingletonTransfer.Regularity.ExceptionalCoarseColourRebalance

/-!
# Energy-stable recolouring with exceptional fine cells

Only the designated good fine cells need source regularity and simultaneous
test concentration.  Every other point retains its original colour.  One
actual global recolouring has coarse regularity with the exact exceptional
point count charged to each coarse cell, and a global edit bound controlled
by the coarse/fine energy gaps plus integer rounding.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} {B : Type w}
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Fintype B] {c : ℕ}

/-- Rebalance the good fine cells towards the actual old coarse colour
distributions, retaining the original colours on every exceptional point.
The same global colouring has coarse regularity and the energy edit bound.
Exceptional mass is measured inside each actual coarse cell. -/
theorem exists_exceptional_energy_stable_colour_rebalance_regular
    (coarse : X → A) (fine : X → B) (parent : B → A)
    (hrefine : ∀ x, coarse x = parent (fine x)) (good : Finset B)
    (f : X → Fin c) (hc : 0 < c)
    (testFine : B → Finset X → Prop) (testCoarse : A → Finset X → Prop)
    (T : B → Finset (Finset X))
    (hcover : ∀ β, β ∈ good → ∀ S,
      testFine β S → S ⊆ labelCell fine β → S ∈ T β)
    (hinter : ∀ α S, testCoarse α S → S ⊆ labelCell coarse α →
      ∀ β, β ∈ good → parent β = α → testFine β (S ∩ labelCell fine β))
    {θ δ γ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hγ : 0 < γ)
    (hreg : ∀ β, β ∈ good → ∀ j,
      RegularOn (labelCell f j) (labelCell fine β) (testFine β)
        (relativeDensity (labelCell f j) (labelCell fine β)) δ)
    (hfailure : ∀ β, β ∈ good → ∀ i,
      (labelCell f i ∩ labelCell fine β).Nonempty →
        2 * (c : ℝ) * ((T β).card + 1) *
          Real.exp (-2 * (θ * (labelCell fine β).card) ^ 2 /
            (labelCell f i ∩ labelCell fine β).card) < 1)
    (ε : Fin c → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hgap : ∀ j,
      partitionEnergy (uniformWeight X) fine (indicator (labelCell f j)) -
        partitionEnergy (uniformWeight X) coarse (indicator (labelCell f j)) ≤ (ε j) ^ 2)
    (hbudget : ∀ α, (labelCell coarse α).Nonempty →
      ((c : ℝ) * ((c : ℝ) + 1) * θ + (c : ℝ) * δ) * (labelCell coarse α).card +
        (Finset.univ.filter (fun β => parent β = α ∧ β ∈ good)).card +
          ((labelCell coarse α).filter (fun x => fine x ∉ good)).card ≤
            γ ^ 2 * (labelCell coarse α).card) :
    ∃ g : X → Fin c,
      (∀ x, fine x ∉ good → g x = f x) ∧
      (∀ α, (labelCell coarse α).Nonempty → ∀ j,
        RegularOn (labelCell g j) (labelCell coarse α) (testCoarse α)
          (relativeDensity (labelCell f j) (labelCell coarse α)) γ) ∧
      ((changedLabels f g).card : ℝ) ≤
        (Fintype.card X : ℝ) / 2 * (∑ j, ε j) + (c / 2 : ℝ) * Fintype.card B := by
  obtain ⟨g, hkeep, _hsize, _hzero, hdisc, hedit⟩ :=
    exists_exceptional_coarse_colour_rebalance_counts coarse fine parent hrefine good f
      (coarseColourDensityTarget hc coarse f)
      (coarseColourDensityTarget_isProbabilityWeight hc coarse f)
      testFine testCoarse T hcover hinter hθ hδ hreg hfailure
  have hpq : coarse.FactorsThrough fine := by
    intro x y hxy
    rw [hrefine x, hrefine y, hxy]
  have hdensity := sum_colour_density_change_le_of_gaps coarse fine f hpq ε hε hgap
  refine ⟨g, hkeep, ?_, ?_⟩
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

/-- Testing each coarse ambient allows the same recolouring to be centred
at its new actual densities with tolerance `2 * γ`.  Both the exceptional
point identities and the energy edit bound remain unchanged. -/
theorem exists_exceptional_energy_stable_colour_rebalance_regular_actual
    (coarse : X → A) (fine : X → B) (parent : B → A)
    (hrefine : ∀ x, coarse x = parent (fine x)) (good : Finset B)
    (f : X → Fin c) (hc : 0 < c)
    (testFine : B → Finset X → Prop) (testCoarse : A → Finset X → Prop)
    (T : B → Finset (Finset X))
    (hcover : ∀ β, β ∈ good → ∀ S,
      testFine β S → S ⊆ labelCell fine β → S ∈ T β)
    (hinter : ∀ α S, testCoarse α S → S ⊆ labelCell coarse α →
      ∀ β, β ∈ good → parent β = α → testFine β (S ∩ labelCell fine β))
    {θ δ γ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (htest : ∀ α, (labelCell coarse α).Nonempty → testCoarse α (labelCell coarse α))
    (hreg : ∀ β, β ∈ good → ∀ j,
      RegularOn (labelCell f j) (labelCell fine β) (testFine β)
        (relativeDensity (labelCell f j) (labelCell fine β)) δ)
    (hfailure : ∀ β, β ∈ good → ∀ i,
      (labelCell f i ∩ labelCell fine β).Nonempty →
        2 * (c : ℝ) * ((T β).card + 1) *
          Real.exp (-2 * (θ * (labelCell fine β).card) ^ 2 /
            (labelCell f i ∩ labelCell fine β).card) < 1)
    (ε : Fin c → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hgap : ∀ j,
      partitionEnergy (uniformWeight X) fine (indicator (labelCell f j)) -
        partitionEnergy (uniformWeight X) coarse (indicator (labelCell f j)) ≤ (ε j) ^ 2)
    (hbudget : ∀ α, (labelCell coarse α).Nonempty →
      ((c : ℝ) * ((c : ℝ) + 1) * θ + (c : ℝ) * δ) * (labelCell coarse α).card +
        (Finset.univ.filter (fun β => parent β = α ∧ β ∈ good)).card +
          ((labelCell coarse α).filter (fun x => fine x ∉ good)).card ≤
            γ ^ 2 * (labelCell coarse α).card) :
    ∃ g : X → Fin c,
      (∀ x, fine x ∉ good → g x = f x) ∧
      (∀ α, (labelCell coarse α).Nonempty → ∀ j,
        RegularOn (labelCell g j) (labelCell coarse α) (testCoarse α)
          (relativeDensity (labelCell g j) (labelCell coarse α)) (2 * γ)) ∧
      ((changedLabels f g).card : ℝ) ≤
        (Fintype.card X : ℝ) / 2 * (∑ j, ε j) + (c / 2 : ℝ) * Fintype.card B := by
  obtain ⟨g, hkeep, hregular, hedit⟩ := exists_exceptional_energy_stable_colour_rebalance_regular
    coarse fine parent hrefine good f hc testFine testCoarse T hcover hinter
    hθ hδ hγ hreg hfailure ε hε hgap hbudget
  exact ⟨g, hkeep,
    fun α hα j => (hregular α hα j).recenter (htest α hα) hγ.le hγ1, hedit⟩

end SingletonTransfer.Regularity
