module

public import SingletonTransfer.Hypergraph.AnchoredCrossEdge
public import SingletonTransfer.Weighted.SetSections

/-! # Actual product edges through sections above one prescribed coordinate edge -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Finset InjectionChannel WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v

variable {I : Type u} {X : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype X] [DecidableEq X] {k m : ℕ}

theorem Independent.no_coordinate_section_edge {G : I → KGraph k X}
    {U : Finset (I → X)} (hU : (pi G).Independent U)
    (i : I) (t : Fin k → X) (ht : tupleEdge t ∈ (G i).edges)
    (s : Fin k → ({j : I // j ≠ i} → X))
    (hs : ∀ l, s l ∈ coordinateSection U i (t l))
    (he : ∀ j : {j : I // j ≠ i}, tupleEdge (fun l => s l j) ∈ (G j.val).edges) : False := by
  let z (l : Fin k) : I → X := (Equiv.piSplitAt i (fun _ : I => X)).symm (t l, s l)
  have hz : tupleEdge z ∈ (pi G).edges := by
    apply (mem_tupleEdge_pi G z).mpr
    intro j
    by_cases hji : j = i
    · subst j
      have hf : (fun l => z l i) = t := by
        funext l
        simp only [z, Equiv.piSplitAt_symm_apply, dite_true]
      rwa [hf]
    · have hf : (fun l => z l j) = fun l => s l ⟨j, hji⟩ := by
        funext l
        simp only [z, Equiv.piSplitAt_symm_apply, hji, dite_false]
      rw [hf]
      exact he ⟨j, hji⟩
  apply hU _ hz
  intro x hx
  obtain ⟨l, rfl⟩ := mem_tupleEdge.mp hx
  exact (mem_coordinateSection U i (t l) (s l)).mp (hs l)

theorem Independent.no_coordinate_cross_completion {G : I → KGraph (m + 2) X}
    {U : Finset (I → X)} (hU : (pi G).Independent U) (i : I)
    (t : Fin (m + 2) → X) (ht : tupleEdge t ∈ (G i).edges)
    {r ε : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hG : ∀ j, (G j).HasMinCodegree ((1 - r) * Fintype.card X))
    (hm : m < Fintype.card X) (herr : ∀ j ≤ m, error (Fin j) X ≤ ε)
    (hb : 0 < coordinateMean (fun _ : I => uniformWeight X) (indicator U) i (t 0))
    (hc : 0 < coordinateMean (fun _ : I => uniformWeight X) (indicator U) i (t 1))
    (hcross : 36 * r ^ 2 <
      coordinateMean (fun _ : I => uniformWeight X) (indicator U) i (t 0) *
        coordinateMean (fun _ : I => uniformWeight X) (indicator U) i (t 1))
    (hbudget : (m : ℝ) * ε +
        4 * ε ^ 2 / coordinateMean (fun _ : I => uniformWeight X) (indicator U) i (t 0) +
        4 * ε ^ 2 / coordinateMean (fun _ : I => uniformWeight X) (indicator U) i (t 1) <
      ∏ l : Fin m, coordinateMean (fun _ : I => uniformWeight X) (indicator U) i (t l.succ.succ)) :
    False := by
  let instX : Nonempty X := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hm)
  let B := coordinateSection U i (t 0)
  let C := coordinateSection U i (t 1)
  let A (l : Fin m) := coordinateSection U i (t l.succ.succ)
  have hmass (a : X) :
      mass (piWeight (fun _ : {j : I // j ≠ i} => uniformWeight X)) (coordinateSection U i a) =
        coordinateMean (fun _ : I => uniformWeight X) (indicator U) i a :=
    mass_coordinateSection (fun _ => isProbabilityWeight_uniformWeight) U i a
  obtain ⟨a, ha, x, y, hx, hy, hxy⟩ := exists_anchored_cross_edge
    (fun j : {j : I // j ≠ i} => G j.val) hr hr3 hε (fun j => hG j.val)
    (fun _ => hm) (fun l hl _ => herr l hl) A B C
    (by simpa only [B, hmass] using hb) (by simpa only [C, hmass] using hc)
    (by simpa only [B, C, hmass] using hcross) (by simpa only [A, B, C, hmass] using hbudget)
  apply hU.no_coordinate_section_edge i t ht (anchoredCompletion a x y)
  · intro l
    cases l using Fin.cases with
    | zero => exact hx
    | succ l =>
      cases l using Fin.cases with
      | zero => exact hy
      | succ l => exact ha l
  · intro j
    simp only [anchoredCompletion_coordinate, tupleEdge_cons]
    exact hxy j

end SingletonTransfer.KGraph
