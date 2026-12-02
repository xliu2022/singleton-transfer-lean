module

public import SingletonTransfer.Weighted.GroupedRootCylinders
public import SingletonTransfer.Weighted.RootMassBudgets
public import SingletonTransfer.Weighted.LargeCoordinateSections
public import SingletonTransfer.Weighted.SmallProductConcentration

/-!
# Concentration of a literal partition into small root fibers

The supplied cylinders are actual coordinate sets with actual outside
section bounds. The conclusion counts exceptional root labels and retains
the literal three-quarter sections, including every zero-mass root label.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.RootPartition

open Finset WeightedKernel
open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} {X : Type v} {R : Type w}
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  [Fintype R] [DecidableEq R]

def largeSection (χ : (I → X) → Option R) (μ : X → ℝ) (i : I) (l : R) : Finset X :=
  univ.filter (fun a => 3 / 4 ≤ coordinateMean (fun _ : I => μ) (indicator (fiber χ l)) i a)

theorem exists_concentrated_root_coordinate (χ : (I → X) → Option R) {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) {r b ξ : ℝ}
    (hr : 0 < r) (hrb : r ≤ b) (hξ : 0 ≤ ξ)
    (hcap : (Fintype.card R : ℝ) * b < 1) (hroot : (Fintype.card R : ℝ) * r < 1)
    (hs : ∀ l, mass (piWeight (fun _ : I => μ)) (fiber χ l) ≤ b)
    (hclosure : ∀ l, r / 2 ≤ mass (piWeight (fun _ : I => μ)) (fiber χ l) →
      ∃ (i : I) (D : Finset X), mass μ D ≤ r ∧
        ∀ a, a ∉ D → coordinateMean (fun _ : I => μ) (indicator (fiber χ l)) i a ≤ ξ)
    (hcover : 2 * mass (piWeight (fun _ : I => μ)) (data χ) + (Fintype.card R : ℝ) * ξ < 1 / 4)
    (hsmall : 4 * ξ < 3 * r / 50) :
    ∃ (j : I) (L : Finset R),
      ((Lᶜ).card : ℝ) * r <
        104 * mass (piWeight (fun _ : I => μ)) (data χ) + 2 * (Fintype.card R : ℝ) * ξ ∧
      (∀ l ∈ L, 9 * r / 10 < mass μ (largeSection χ μ j l)) ∧
      ∀ l l', l ≠ l' → Disjoint (largeSection χ μ j l) (largeSection χ μ j l') := by
  classical
  let ω := piWeight (fun _ : I => μ)
  let s (l : R) := mass ω (fiber χ l)
  let w := mass ω (data χ)
  let κ := 2 * w + (Fintype.card R : ℝ) * ξ
  let H := univ.filter (fun l => r / 2 ≤ s l)
  have hω : Palette.IsProbabilityWeight ω := isProbabilityWeight_pi (fun _ => hμ)
  have hsum : ∑ l, s l = 1 - w := by
    have hh := data_mass_add_root_masses χ hω
    change w + ∑ l, s l = 1 at hh
    linarith only [hh]
  have hchoice (l : R) : ∃ (i : I) (D : Finset X),
      l ∈ H → mass μ D ≤ r ∧
        ∀ a, a ∉ D → coordinateMean (fun _ : I => μ) (indicator (fiber χ l)) i a ≤ ξ := by
    by_cases hl : l ∈ H
    · obtain ⟨i, D, hD, hout⟩ := hclosure l (mem_filter.mp hl).2
      exact ⟨i, D, fun _ => ⟨hD, hout⟩⟩
    · exact ⟨Classical.choice ‹Nonempty I›, ∅, fun h => (hl h).elim⟩
  choose c D hD using hchoice
  let B := groupCylinders H c D
  let v (i : I) := mass μ (B i)
  have hDc (l : R) (hl : l ∈ H) : mass μ (D l) ≤ r := (hD l hl).1
  have hv0 (i : I) : 0 ≤ v i := mass_nonneg hμ.1 _
  have hvs : ∑ i, v i < 1 := by
    have hh := sum_mass_groupCylinders_le hμ.1 H c D hDc
    have hcard := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ H) :
      (H.card : ℝ) ≤ Fintype.card R) hr.le
    exact (hh.trans hcard).trans_lt hroot
  have hlight : ∑ l ∈ Hᶜ, s l < w := by
    have he : Hᶜ = univ.filter (fun l => s l < r / 2) := by
      ext l
      simp only [H, mem_compl, mem_filter, mem_univ, true_and, not_le]
    rw [he]
    exact light_root_mass_lt s hs hrb hsum hcap
  have hprod : ∏ i, (1 - v i) ≤ κ := by
    have hc := grouped_cylinders_uncovered_mass hμ χ H c D hξ (fun l hl => (hD l hl).2)
    have he := mass_compl_eq_one_sub hω (coordinateSliceUnion B)
    have hu := mass_coordinateSliceUnion (fun _ : I => hμ) B
    have hcount := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ H) :
      (H.card : ℝ) ≤ Fintype.card R) hξ
    change mass ω (coordinateSliceUnion B)ᶜ ≤ w + (∑ l ∈ Hᶜ, s l) + (H.card : ℝ) * ξ at hc
    change mass ω (coordinateSliceUnion B) = 1 - ∏ i, (1 - v i) at hu
    dsimp only [κ]
    linarith only [hc, he, hu, hcount, hlight]
  obtain ⟨j, _, hgap⟩ := CoordinateBudget.exists_coordinate_of_small_product v hv0 hvs hprod hcover
  let P := groupRoots H c j
  let L := P.filter (fun l => 99 * r / 100 ≤ s l)
  have hprimary : ((Pᶜ).card : ℝ) * r < 2 * κ := by
    have hj := mass_groupCylinders_le hμ.1 H c D hDc j
    change v j ≤ (P.card : ℝ) * r at hj
    rw [card_compl, Nat.cast_sub (card_le_univ P)]
    nlinarith only [hj, hroot, hgap]
  have hexc := exceptional_root_count_mul_lt s P hr.le hs hrb hsum hcap hprimary
  refine ⟨j, L, ?_, ?_, ?_⟩
  · change ((Lᶜ).card : ℝ) * r < 104 * w + 2 * (Fintype.card R : ℝ) * ξ
    change ((Lᶜ).card : ℝ) * r < 2 * κ + 100 * w at hexc
    dsimp only [κ] at hexc
    linarith only [hexc]
  · intro l hl
    obtain ⟨hlP, hlmass⟩ := mem_filter.mp hl
    obtain ⟨hlH, hlj⟩ := mem_filter.mp hlP
    have hp1 (a : X) : coordinateMean (fun _ : I => μ) (indicator (fiber χ l)) j a ≤ 1 :=
      coordinateMean_le (fun _ => hμ) (fun x => by unfold indicator; split_ifs <;> norm_num) j a
    have hm : mean μ (coordinateMean (fun _ : I => μ) (indicator (fiber χ l)) j) = s l := by
      rw [mean_coordinateMean (fun _ => hμ), mean_indicator]
    apply large_section_mass_gt hμ _ hp1 (D l) hξ (hD l hlH).1
    · intro a ha
      have hh := (hD l hlH).2 a ha
      rwa [hlj] at hh
    · rwa [hm]
    · exact hsmall
  · intro l l' hll'
    exact large_sections_disjoint
      (fun l a => coordinateMean (fun _ : I => μ) (indicator (fiber χ l)) j a)
      (fun l a => coordinateMean_nonneg (fun _ => hμ.1)
        (fun x => by unfold indicator; split_ifs <;> norm_num) j a)
      (root_sections_sum_le χ (fun _ => hμ) j) hll'

end SingletonTransfer.RootPartition
