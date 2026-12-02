module

public import SingletonTransfer.Hypergraph.CoordinateSectionCrossEdge

/-! # The actual small co-neighborhood closes a coordinate of heavy values -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Finset InjectionChannel WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v

variable {I : Type u} {X : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype X] [DecidableEq X] {m : ℕ}

def heavyCompletionTuple (a : Fin (m + 2) ↪ X) (c : X) : Fin (m + 3) → X :=
  Fin.cons (a 0) (Fin.cons (a 1) (Fin.cons c (fun j => a j.succ.succ)))

omit [Fintype X] in
theorem tupleEdge_heavyCompletionTuple (a : Fin (m + 2) ↪ X) (c : X) :
    tupleEdge (heavyCompletionTuple a c) = insert c (used a) := by
  have ha : (a : Fin (m + 2) → X) = Fin.cons (a 0) (Fin.cons (a 1) (fun j => a j.succ.succ)) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases <;> rfl
  have hu : used a = tupleEdge (a : Fin (m + 2) → X) := rfl
  rw [hu, ha]
  simp only [heavyCompletionTuple, tupleEdge_cons, insert_comm]

omit [Fintype X] [DecidableEq X] in
theorem heavyCompletionTuple_zero (a : Fin (m + 2) ↪ X) (c : X) :
    heavyCompletionTuple a c 0 = a 0 := rfl

omit [Fintype X] [DecidableEq X] in
theorem heavyCompletionTuple_one (a : Fin (m + 2) ↪ X) (c : X) :
    heavyCompletionTuple a c 1 = a 1 := rfl

omit [Fintype X] [DecidableEq X] in
theorem prod_heavyCompletionTuple (a : Fin (m + 2) ↪ X) (c : X) (s : X → ℝ) :
    (∏ j : Fin (m + 1), s (heavyCompletionTuple a c j.succ.succ)) =
      s c * ∏ j : Fin m, s (a j.succ.succ) := by
  change (∏ j : Fin (m + 1), s ((Fin.cons c (fun l : Fin m => a l.succ.succ) : Fin (m + 1) → X) j)) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem Independent.section_small_outside_heavy_closure
    {G : I → KGraph (m + 3) X} {U : Finset (I → X)} (hU : (pi G).Independent U)
    (i : I) (a : Fin (m + 2) ↪ X) {r ε τ ξ : ℝ}
    (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε) (hτ : 0 < τ) (hξ : 0 < ξ)
    (hG : ∀ j, (G j).HasMinCodegree ((1 - r) * Fintype.card X))
    (hm : m + 1 < Fintype.card X) (herr : ∀ j ≤ m + 1, error (Fin j) X ≤ ε)
    (hheavy : ∀ j, τ ≤ coordinateMean (fun _ : I => uniformWeight X) (indicator U) i (a j))
    (hcross : 36 * r ^ 2 < τ ^ 2)
    (hbudget : ((m + 1 : ℕ) : ℝ) * ε + 8 * ε ^ 2 / τ < ξ * τ ^ m)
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
  apply hU.no_coordinate_cross_completion i t ht hr hr3 hε hG hm herr hb hd (hcross.trans_le hprod)
  have he : 4 * ε ^ 2 / τ + 4 * ε ^ 2 / τ = 8 * ε ^ 2 / τ := by ring
  linarith only [hdiv₀, hdiv₁, hbudget, hanchors, he]

theorem HasMinCodegree.heavy_closure_mass {G : KGraph (m + 3) X} {r : ℝ}
    (hG : G.HasMinCodegree ((1 - r) * Fintype.card X))
    (hn : 0 < Fintype.card X) (a : Fin (m + 2) ↪ X) :
    mass (uniformWeight X) ((G.neighbors (used a))ᶜ) ≤ r := by
  let instX : Nonempty X := Fintype.card_pos_iff.mp hn
  have hdeg := hG (used a) (by simp only [card_used, Fintype.card_fin])
  have hmass : mass (uniformWeight X) (G.neighbors (used a)) =
      (G.codegree (used a) : ℝ) / Fintype.card X := by
    simp only [mass, uniformWeight, sum_const, nsmul_eq_mul, mul_one_div, codegree]
  rw [mass_compl_eq_one_sub isProbabilityWeight_uniformWeight, hmass]
  have hh := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr hdeg
  linarith only [hh]

end SingletonTransfer.KGraph
