module

public import SingletonTransfer.Structure.CancellativePairCovered
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The sharp Lagrangian bound for cancellative triple systems

At a positive optimal pair-covered support, every distinct pair has exactly
one completion. Stationarity and the sum of link degrees give
`n * p = 1 - sum(w_i^2)`. Cauchy--Schwarz bounds the right side by `1-1/n`;
for `n >= 3`, this gives `p <= 2/9`. The optimal support is constructed by
the proved finite mass-merging theorem, not assumed for the original graph.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Palette Constructions
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A pair-covered positive optimal support satisfies the sharp `n`-vertex
stationarity bound. -/
theorem lagrangian_bound_of_pairCovered_homFree_f5 (G : KGraph 3 V)
    (hfree : G.HomFree f5) (hcover : PairCoveredOn G.toPalette Finset.univ)
    (w : V → ℝ) (hw : IsProbabilityWeight w) (hpos : ∀ x, 0 < w x)
    (hopt : weightedValue G.toPalette w = lagrangian G.toPalette)
    (hn : 0 < Fintype.card V) :
    lagrangian G.toPalette ≤
      ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ^ 2 := by
  have hdeg (x : V) : conditionalDegree G.toPalette w 0 x = lagrangian G.toPalette :=
    G.toPalette_symmetric.conditionalDegree_eq_lagrangian (by decide) hw hopt 0 (hpos x)
  have hid : (Fintype.card V : ℝ) * lagrangian G.toPalette = 1 - ∑ x : V, w x ^ 2 := by
    simpa only [hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      sum_conditionalDegree_of_pairCovered_homFree_f5 G hfree hcover w hw
  have hc : 1 ≤ (Fintype.card V : ℝ) * ∑ x : V, w x ^ 2 := by
    simpa [hw.2, mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun _ => (1 : ℝ))
  have hm := congrArg (fun z : ℝ => (Fintype.card V : ℝ) * z) hid
  have hn' : 0 < (Fintype.card V : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn) 2
  apply (le_div_iff₀ hn').mpr
  nlinarith

/-- The sharp `2/9` bound on a positive optimal pair-covered support. -/
theorem lagrangian_le_two_ninths_of_pairCovered_homFree_f5 (G : KGraph 3 V)
    (hfree : G.HomFree f5) (hcover : PairCoveredOn G.toPalette Finset.univ)
    (w : V → ℝ) (hw : IsProbabilityWeight w) (hpos : ∀ x, 0 < w x)
    (hopt : weightedValue G.toPalette w = lagrangian G.toPalette) :
    lagrangian G.toPalette ≤ (2 / 9 : ℝ) := by
  by_cases hvalue : lagrangian G.toPalette ≤ 0
  · exact hvalue.trans (by norm_num)
  have ht : G.toPalette.tuples.Nonempty := by
    by_contra hnone
    have hz : G.toPalette.tuples = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
    have he : weightedValue G.toPalette w = 0 := by simp [weightedValue, hz]
    rw [hopt] at he
    exact hvalue he.le
  obtain ⟨t, ht⟩ := ht
  have hn : 3 ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective t (G.toPalette_rainbow t ht)
  have hb := lagrangian_bound_of_pairCovered_homFree_f5 G hfree hcover w hw hpos hopt (by omega)
  have hnr : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hn2 : 0 < (Fintype.card V : ℝ) ^ 2 := pow_pos (by linarith) 2
  have hpoly : 9 * ((Fintype.card V : ℝ) - 1) ≤ 2 * (Fintype.card V : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * (Fintype.card V : ℝ) - 3 by linarith)
      (show 0 ≤ (Fintype.card V : ℝ) - 3 by linarith)]
  exact hb.trans ((div_le_iff₀ hn2).mpr (by nlinarith))

/-- Every actual F₅-hom-free triple system has Lagrangian at most `2/9`.
The pair-covered optimal support used in the proof is obtained internally. -/
theorem lagrangian_le_two_ninths_of_homFree_f5 (G : KGraph 3 V)
    (hfree : G.HomFree f5) : lagrangian G.toPalette ≤ (2 / 9 : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · let : IsEmpty V := hV
    simp only [lagrangian_of_isEmpty]
    norm_num
  · let : Nonempty V := hV
    obtain ⟨s, _, w, hw, hpos, hlag, hopt, hcover⟩ :=
      exists_pairCovered_induced_optimum G.toPalette G.toPalette_rainbow
    rw [← toPalette_induce] at hlag hopt hcover
    rw [← hlag]
    exact lagrangian_le_two_ninths_of_pairCovered_homFree_f5 (G.induce s)
      (hfree.precomp (G.induceEmbedding s).toHom) hcover w hw hpos hopt

theorem Cancellative.lagrangian_le_two_ninths {G : KGraph 3 V} (hG : G.Cancellative) :
    lagrangian G.toPalette ≤ (2 / 9 : ℝ) :=
  lagrangian_le_two_ninths_of_homFree_f5 G hG.homFree_f5

/-- On an optimal support with at least four positive colors, the stronger
stationarity bound is uniformly separated from `2/9`. -/
theorem lagrangian_le_three_sixteenths_of_pairCovered_homFree_f5
    (G : KGraph 3 V) (hfree : G.HomFree f5)
    (hcover : PairCoveredOn G.toPalette Finset.univ)
    (w : V → ℝ) (hw : IsProbabilityWeight w) (hpos : ∀ x, 0 < w x)
    (hopt : weightedValue G.toPalette w = lagrangian G.toPalette)
    (hn : 4 ≤ Fintype.card V) : lagrangian G.toPalette ≤ (3 / 16 : ℝ) := by
  have hb := lagrangian_bound_of_pairCovered_homFree_f5 G hfree hcover w hw hpos hopt (by omega)
  have hnr : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hn2 : 0 < (Fintype.card V : ℝ) ^ 2 := pow_pos (by linarith) 2
  have hpoly : 16 * ((Fintype.card V : ℝ) - 1) ≤ 3 * (Fintype.card V : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 3 * (Fintype.card V : ℝ) - 4 by linarith)
      (show 0 ≤ (Fintype.card V : ℝ) - 4 by linarith)]
  exact hb.trans ((div_le_iff₀ hn2).mpr (by nlinarith))

/-- A direct finite edge bound for every cancellative triple system. -/
theorem Cancellative.edges_card_le_cube_div_twenty_seven
    {G : KGraph 3 V} (hG : G.Cancellative) :
    (G.edges.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 / 27 := by
  by_cases hn : 0 < Fintype.card V
  · have h := (G.uniformValue_le_lagrangian hn).trans hG.lagrangian_le_two_ninths
    rw [uniformValue_eq] at h
    norm_num only [Nat.factorial] at h
    have hden : 0 < (Fintype.card V : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) 3
    have hmul := (div_le_iff₀ hden).mp h
    linarith
  · have hz : Fintype.card V = 0 := by omega
    have hc := G.edges_card_le_choose
    rw [hz] at hc
    norm_num at hc
    simp [hc, hz]

end SingletonTransfer.KGraph
