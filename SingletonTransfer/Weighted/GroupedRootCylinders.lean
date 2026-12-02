module

public import SingletonTransfer.Weighted.RootPartitionFibers
public import Mathlib.Data.Finset.Sigma

/-! # Grouping actual root closure cylinders and accounting for uncovered mass -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.RootPartition

open Finset WeightedKernel
open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} {X : Type v} {R : Type w}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

def groupRoots (H : Finset R) (c : R → I) (i : I) : Finset R := H.filter (fun l => c l = i)

def groupCylinders (H : Finset R) (c : R → I) (D : R → Finset X) (i : I) : Finset X :=
  (groupRoots H c i).biUnion D

omit [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] in
theorem sum_card_groupRoots (H : Finset R) (c : R → I) :
    (∑ i, (groupRoots H c i).card) = H.card := by
  simpa only [groupRoots, mem_univ, filter_true] using
    sum_card_fiberwise_eq_card_filter H (univ : Finset I) c

omit [Fintype I] [Fintype X] [Fintype R] [DecidableEq R] in
theorem subset_groupCylinders (H : Finset R) (c : R → I) (D : R → Finset X)
    {l : R} (hl : l ∈ H) : D l ⊆ groupCylinders H c D (c l) := by
  intro x hx
  exact mem_biUnion.mpr ⟨l, mem_filter.mpr ⟨hl, rfl⟩, hx⟩

omit [Fintype I] [Fintype X] [Fintype R] [DecidableEq R] in
theorem mass_groupCylinders_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (H : Finset R) (c : R → I) (D : R → Finset X) {r : ℝ}
    (hD : ∀ l ∈ H, mass μ (D l) ≤ r) (i : I) :
    mass μ (groupCylinders H c D i) ≤ ((groupRoots H c i).card : ℝ) * r := by
  apply (mass_biUnion_le hμ (groupRoots H c i) D).trans
  simpa only [sum_const, nsmul_eq_mul] using
    sum_le_sum (fun l (hl : l ∈ groupRoots H c i) => hD l (mem_filter.mp hl).1)

omit [Fintype X] [Fintype R] [DecidableEq R] in
theorem sum_mass_groupCylinders_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (H : Finset R) (c : R → I) (D : R → Finset X) {r : ℝ}
    (hD : ∀ l ∈ H, mass μ (D l) ≤ r) :
    (∑ i, mass μ (groupCylinders H c D i)) ≤ (H.card : ℝ) * r := by
  calc
    _ ≤ ∑ i, ((groupRoots H c i).card : ℝ) * r :=
      sum_le_sum (fun i _ => mass_groupCylinders_le hμ H c D hD i)
    _ = _ := by rw [← sum_mul, ← Nat.cast_sum, sum_card_groupRoots]

theorem grouped_cylinders_uncovered_mass {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (χ : (I → X) → Option R) (H : Finset R) (c : R → I) (D : R → Finset X)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hout : ∀ l ∈ H, ∀ a, a ∉ D l →
      coordinateMean (fun _ : I => μ) (indicator (fiber χ l)) (c l) a ≤ ξ) :
    mass (piWeight (fun _ : I => μ)) (coordinateSliceUnion (groupCylinders H c D))ᶜ ≤
      mass (piWeight (fun _ : I => μ)) (data χ) +
        (∑ l ∈ Hᶜ, mass (piWeight (fun _ : I => μ)) (fiber χ l)) + (H.card : ℝ) * ξ := by
  let ω := piWeight (fun _ : I => μ)
  let C := coordinateSliceUnion (groupCylinders H c D)
  let L (l : R) := fiber χ l \ C
  have hω : Palette.IsProbabilityWeight ω := isProbabilityWeight_pi (fun _ => hμ)
  have hLH (l : R) (hl : l ∈ H) : mass ω (L l) ≤ ξ := by
    have hsub : L l ⊆ (fiber χ l).filter (fun x => x (c l) ∉ D l) := by
      intro x hx
      obtain ⟨hxF, hxC⟩ := mem_sdiff.mp hx
      refine mem_filter.mpr ⟨hxF, ?_⟩
      intro hxD
      exact hxC ((mem_coordinateSliceUnion _ x).mpr
        ⟨c l, subset_groupCylinders H c D hl hxD⟩)
    exact (mass_mono hω.1 hsub).trans
      (mass_off_cylinder_le (fiber χ l) (fun _ => hμ) (c l) (D l) hξ (hout l hl))
  have hcover : Cᶜ ⊆ data χ ∪ univ.biUnion L := by
    intro x hx
    have hxC := mem_compl.mp hx
    cases hxχ : χ x with
    | none => exact mem_union.mpr (Or.inl ((mem_data χ x).mpr hxχ))
    | some l =>
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨l, mem_univ _, mem_sdiff.mpr ⟨(mem_fiber χ l x).mpr hxχ, hxC⟩⟩))
  have hsumH : (∑ l ∈ H, mass ω (L l)) ≤ (H.card : ℝ) * ξ := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hLH
  have hsumL : (∑ l ∈ Hᶜ, mass ω (L l)) ≤ ∑ l ∈ Hᶜ, mass ω (fiber χ l) :=
    sum_le_sum (fun l _ => mass_mono hω.1 sdiff_subset)
  have htotal : (∑ l, mass ω (L l)) ≤
      (∑ l ∈ Hᶜ, mass ω (fiber χ l)) + (H.card : ℝ) * ξ := by
    have he := sum_add_sum_compl H (fun l => mass ω (L l))
    linarith only [he, hsumH, hsumL]
  exact (mass_mono hω.1 hcover).trans ((mass_union_le hω.1 _ _).trans
    (by
      have hh := (mass_biUnion_le hω.1 univ L).trans htotal
      linarith only [hh]))

end SingletonTransfer.RootPartition
