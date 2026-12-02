module

public import SingletonTransfer.Theorems.CliqueFiveCherryDensity
public import SingletonTransfer.Theorems.ExplicitCherrySequenceLower
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The explicit effective cherry-density sequence

The already executable finite graph construction now has its numerical
density, together with the explicit rational palette excluding it in
every vertex order. The conclusions include the zero-root boundary case.
-/

@[expose] public section

namespace SingletonTransfer.CherrySeed

open Palette WeightedKernel TestSystem Filter
open scoped Topology

theorem sequenceGraph_exact_density (r : ℕ) :
    CherryDensity.density (fun _ : Unit => sequenceGraph r) =
      (2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 3) := by
  rw [(sequenceGraph_spec r).2.1, cliqueFive_cherry_density_eq_one_third, psi_one_third]

theorem treePalette_exact_density (r : ℕ) :
    DirectedDensity.density (fun _ : Unit => (treePalette r).palette) =
      (2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 3) := by
  rw [treePalette_density, cliqueFive_directed_density_eq_one_third, psi_one_third]

/-- Both the graph and the explicit palette are fixed actual constructions.
The probability law is the real cast of the computable rational law. -/
theorem explicit_cherry_sequence_spec (r : ℕ) :
    (sequenceGraph r).edges.Nonempty ∧
      CherryDensity.density (fun _ : Unit => sequenceGraph r) =
        (2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 3) ∧
      IsProbabilityWeight (explicitSeedWeight r) ∧
      (∀ c, (explicitSeedRationalWeight r c : ℝ) = explicitSeedWeight r c) ∧
      (explicitSeedPalette r).CompletionDegreeAtLeast (explicitSeedWeight r)
        ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 3)) ∧
      (∃ (f : Fin 3) (x : OtherPositions f → SeedRootColor r),
        mass (explicitSeedWeight r) ((explicitSeedPalette r).completionSet f x) =
          (2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 3)) ∧
      (∀ o : LinearOrder (Fin (sequenceOrder r)),
        letI : LinearOrder (Fin (sequenceOrder r)) := o
        ¬ Nonempty (KGraph.FaceColouring (sequenceGraph r) (explicitSeedPalette r))) :=
  ⟨(sequenceGraph_spec r).1, sequenceGraph_exact_density r, explicitSeedWeight_probability r,
    explicitSeedWeight_rat r, (explicitSeedPalette_completionDegree_exact r).1,
    (explicitSeedPalette_completionDegree_exact r).2, explicitSeedPalette_no_sequence_colouring r⟩

theorem sequenceGraph_density_first_values :
    (CherryDensity.density (fun _ : Unit => sequenceGraph 1),
      CherryDensity.density (fun _ : Unit => sequenceGraph 2),
      CherryDensity.density (fun _ : Unit => sequenceGraph 3)) =
      ((3 / 5 : ℝ), (5 / 7 : ℝ), (7 / 9 : ℝ)) := by
  norm_num [sequenceGraph_exact_density]

theorem sequenceGraph_density_strictMono :
    StrictMono (fun r => CherryDensity.density (fun _ : Unit => sequenceGraph r)) := by
  intro r s hrs
  change CherryDensity.density (fun _ : Unit => sequenceGraph r) <
    CherryDensity.density (fun _ : Unit => sequenceGraph s)
  rw [sequenceGraph_exact_density, sequenceGraph_exact_density]
  have hr : (0 : ℝ) < 2 * (r : ℝ) + 3 := by positivity
  have hs : (0 : ℝ) < 2 * (s : ℝ) + 3 := by positivity
  apply (div_lt_div_iff₀ hr hs).mpr
  have h : (r : ℝ) < s := by exact_mod_cast hrs
  nlinarith

theorem sequenceGraph_density_tendsto_one :
    Tendsto (fun r => CherryDensity.density (fun _ : Unit => sequenceGraph r)) atTop (𝓝 1) := by
  have hden : Tendsto (fun r : ℕ => 2 * (r : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ 3
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hinv : Tendsto (fun r : ℕ => 2 / (2 * (r : ℝ) + 3)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, ← div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hden).const_mul 2
  have heq (r : ℕ) : CherryDensity.density (fun _ : Unit => sequenceGraph r) =
      1 - 2 / (2 * (r : ℝ) + 3) := by
    rw [sequenceGraph_exact_density]
    have hden : 2 * (r : ℝ) + 3 ≠ 0 := by positivity
    field_simp
    ring
  simpa only [heq, sub_zero] using tendsto_const_nhds.sub hinv

end SingletonTransfer.CherrySeed
