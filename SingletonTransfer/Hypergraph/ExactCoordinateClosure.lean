module

public import SingletonTransfer.Hypergraph.ExactAnchoredCrossEdge
public import SingletonTransfer.Hypergraph.ProductRootClosure

/-! # Closure cylinders with the exact `(m-1) ε` anchor budget -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.InjectionChannel

open Reduced.Sampling WeightedKernel

universe u

variable {X : Type u} [Fintype X]

theorem exactError_le_error (m : ℕ) (hm : m < Fintype.card X) :
    exactError m (Fintype.card X) ≤ error (Fin m) X := by
  by_cases hm0 : m = 0
  · subst m
    simp [error, exactError_zero]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hn1 : (1 : ℝ) < Fintype.card X := by exact_mod_cast (show 1 < Fintype.card X by omega)
  have hmn : (m : ℝ) < Fintype.card X := by exact_mod_cast hm
  have hd : 0 < (Fintype.card X : ℝ) - m := sub_pos.mpr hmn
  have hd1 : 0 < (Fintype.card X : ℝ) - 1 := sub_pos.mpr hn1
  have hc : 1 / ((Fintype.card X : ℝ) - 1) ≤
      (m : ℝ) / ((Fintype.card X : ℝ) - m) := by
    apply (div_le_div_iff₀ hd1 hd).mpr
    nlinarith only [hm1, hn1]
  have hb0 : 0 ≤ (m : ℝ) / ((Fintype.card X : ℝ) - m) := by positivity
  have hs := mul_le_mul_of_nonneg_left hc hb0
  have he : exactError m (Fintype.card X) ^ 2 =
      ((m : ℝ) / ((Fintype.card X : ℝ) - m)) *
        (1 / ((Fintype.card X : ℝ) - 1)) := by
    rw [exactError_sq hm]
    field_simp
  simp only [error, denominator, Fintype.card_fin]
  nlinarith only [he, hs, hb0, exactError_nonneg m (Fintype.card X)]

end SingletonTransfer.InjectionChannel

namespace SingletonTransfer.KGraph

open Finset InjectionChannel WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v
variable {I : Type u} {X : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype X] [DecidableEq X] {m : ℕ}

theorem Independent.no_coordinate_cross_completion_exact {G : I → KGraph (m + 2) X}
    {U : Finset (I → X)} (hU : (pi G).Independent U) (i : I)
    (t : Fin (m + 2) → X) (ht : tupleEdge t ∈ (G i).edges)
    {r ε : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hG : ∀ j, (G j).HasMinCodegree ((1 - r) * Fintype.card X))
    (hm : m < Fintype.card X) (herr : ∀ j ≤ m, exactError j (Fintype.card X) ≤ ε)
    (hb : 0 < coordinateMean (fun _ : I => uniformWeight X) (indicator U) i (t 0))
    (hc : 0 < coordinateMean (fun _ : I => uniformWeight X) (indicator U) i (t 1))
    (hcross : 36 * r ^ 2 <
      coordinateMean (fun _ : I => uniformWeight X) (indicator U) i (t 0) *
        coordinateMean (fun _ : I => uniformWeight X) (indicator U) i (t 1))
    (hbudget : ((m - 1 : ℕ) : ℝ) * ε +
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
  obtain ⟨a, ha, x, y, hx, hy, hxy⟩ := exists_anchored_cross_edge_exact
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

theorem Independent.section_small_outside_heavy_closure_exact
    {G : I → KGraph (m + 3) X} {U : Finset (I → X)} (hU : (pi G).Independent U)
    (i : I) (a : Fin (m + 2) ↪ X) {r ε τ ξ : ℝ}
    (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε) (hτ : 0 < τ) (hξ : 0 < ξ)
    (hG : ∀ j, (G j).HasMinCodegree ((1 - r) * Fintype.card X))
    (hm : m + 1 < Fintype.card X) (herr : ∀ j ≤ m + 1, exactError j (Fintype.card X) ≤ ε)
    (hheavy : ∀ j, τ ≤ coordinateMean (fun _ : I => uniformWeight X) (indicator U) i (a j))
    (hcross : 36 * r ^ 2 < τ ^ 2)
    (hbudget : (m : ℝ) * ε + 8 * ε ^ 2 / τ < ξ * τ ^ m)
    (c : X) (hc : c ∈ (G i).neighbors (used a)) :
    coordinateMean (fun _ : I => uniformWeight X) (indicator U) i c ≤ ξ := by
  by_contra hlarge
  have hsc : ξ < coordinateMean (fun _ : I => uniformWeight X) (indicator U) i c := lt_of_not_ge hlarge
  let s (x : X) := coordinateMean (fun _ : I => uniformWeight X) (indicator U) i x
  let t := heavyCompletionTuple a c
  have ht : tupleEdge t ∈ (G i).edges := by
    change tupleEdge (heavyCompletionTuple a c) ∈ (G i).edges
    rw [tupleEdge_heavyCompletionTuple]
    exact mem_neighbors.mp hc
  have hb₀ : τ ≤ s (t 0) := by simpa only [t, heavyCompletionTuple_zero, s] using hheavy 0
  have hb₁ : τ ≤ s (t 1) := by simpa only [t, heavyCompletionTuple_one, s] using hheavy 1
  have hb : 0 < s (t 0) := hτ.trans_le hb₀
  have hd : 0 < s (t 1) := hτ.trans_le hb₁
  have hprod : τ ^ 2 ≤ s (t 0) * s (t 1) := by
    simpa only [pow_two] using mul_le_mul hb₀ hb₁ hτ.le (hτ.le.trans hb₀)
  have hnum : 0 ≤ 4 * ε ^ 2 := by positivity
  have hdiv₀ : 4 * ε ^ 2 / s (t 0) ≤ 4 * ε ^ 2 / τ :=
    div_le_div_of_nonneg_left hnum hτ hb₀
  have hdiv₁ : 4 * ε ^ 2 / s (t 1) ≤ 4 * ε ^ 2 / τ :=
    div_le_div_of_nonneg_left hnum hτ hb₁
  have htail : τ ^ m ≤ ∏ j : Fin m, s (a j.succ.succ) := by
    have h := Finset.prod_le_prod₀ (s := (univ : Finset (Fin m)))
      (f := fun _ => τ) (g := fun j => s (a j.succ.succ)) (fun _ _ => hτ.le)
      (fun j _ => hheavy j.succ.succ)
    simpa only [prod_const, card_univ, Fintype.card_fin] using h
  have hanchors : ξ * τ ^ m < ∏ j : Fin (m + 1), s (t j.succ.succ) := by
    change ξ * τ ^ m < ∏ j : Fin (m + 1), s (heavyCompletionTuple a c j.succ.succ)
    rw [prod_heavyCompletionTuple]
    exact (mul_lt_mul_of_pos_right hsc (pow_pos hτ m)).trans_le
      (mul_le_mul_of_nonneg_left htail (hξ.le.trans hsc.le))
  apply hU.no_coordinate_cross_completion_exact i t ht hr hr3 hε hG hm herr hb hd (hcross.trans_le hprod)
  simp only [Nat.add_sub_cancel]
  have he : 4 * ε ^ 2 / τ + 4 * ε ^ 2 / τ = 8 * ε ^ 2 / τ := by ring
  linarith only [hdiv₀, hdiv₁, hbudget, hanchors, he]

end SingletonTransfer.KGraph
