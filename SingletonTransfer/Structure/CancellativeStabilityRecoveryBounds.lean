module

public import SingletonTransfer.Structure.CancellativeStabilityRecovery

/-!
# Quantitative error budget for the actual recovered tripartition

The discarded vertices consist of the original complement of the retained
ordinary graph, at most `3 ε |R|` uncovered core vertices, and at most two
flipped parts of size `3 ε |R|`.  Two missing-pair families cost at most
`6 ε |R|²`.  Charging actual hyperedges gives the explicit constant 15.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph.CancellativeColorFrame

open Structure
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
  {H : KGraph 3 V} (F : CancellativeColorFrame H)

/-- Combine the actual three core budgets into a count of original bad
edges.  Each premise concerns an explicitly defined finite set. -/
theorem recovery_bad_edge_count_of_budgets
    (hH : H.Cancellative) (h4 : F.graph.CliqueFree 4) (R : Finset V) (main : Fin 3)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcore : ((Finset.univ \ Finset.univ.biUnion (F.corePart R)).card : ℝ) ≤
      (Finset.univ \ R).card + 3 * ε * R.card)
    (hflip : ∀ i : Fin 3, i ≠ main →
      ((F.flippedPart R i).card : ℝ) ≤ 3 * ε * R.card)
    (hpairs : ∀ i : Fin 3, i ≠ main →
      ((missingOrderedPairs F.graph (F.normalPart R main) (F.normalPart R i)).card : ℝ) ≤
        3 * ε * (R.card : ℝ)^2) :
    ((H.edges \ (tripartiteGraph (F.recoveryLabel R main)).edges).card : ℝ) ≤
      ((Finset.univ \ R).card : ℝ) * (Fintype.card V : ℝ)^2 +
        15 * ε * (Fintype.card V : ℝ)^3 := by
  have hsumflip : (∑ i ∈ Finset.univ.erase main, ((F.flippedPart R i).card : ℝ)) ≤
      6 * ε * R.card := by
    calc
      _ ≤ ∑ _i ∈ Finset.univ.erase main, 3 * ε * R.card :=
        Finset.sum_le_sum fun i hi => hflip i (Finset.mem_erase.mp hi).1
      _ = _ := by simp; ring
  have hsumb : (∑ i ∈ Finset.univ.erase main,
      ((missingOrderedPairs F.graph (F.normalPart R main) (F.normalPart R i)).card : ℝ)) ≤
      6 * ε * (R.card : ℝ)^2 := by
    calc
      _ ≤ ∑ _i ∈ Finset.univ.erase main, 3 * ε * (R.card : ℝ)^2 :=
        Finset.sum_le_sum fun i hi => hpairs i (Finset.mem_erase.mp hi).1
      _ = _ := by simp; ring
  have hvertices : ((F.recoveryBadVertices R main).card : ℝ) ≤
      (Finset.univ \ R).card + 9 * ε * R.card := by
    have hb : ((F.recoveryBadVertices R main).card : ℝ) ≤
        ((Finset.univ \ Finset.univ.biUnion (F.corePart R)).card : ℝ) +
          ∑ i ∈ Finset.univ.erase main, ((F.flippedPart R i).card : ℝ) := by
      exact_mod_cast F.recoveryBadVertices_card_le hH R main
    linarith
  have hp : ((F.recoveryBadPairs R main).card : ℝ) ≤ 6 * ε * (R.card : ℝ)^2 := by
    have hb : ((F.recoveryBadPairs R main).card : ℝ) ≤
        ∑ i ∈ Finset.univ.erase main,
          ((missingOrderedPairs F.graph (F.normalPart R main) (F.normalPart R i)).card : ℝ) := by
      exact_mod_cast F.recoveryBadPairs_card_le R main
    exact hb.trans hsumb
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hRN : (R.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ R
  have hR2 : (R.card : ℝ)^2 ≤ (Fintype.card V : ℝ)^2 := by
    simpa only [pow_two] using mul_self_le_mul_self (Nat.cast_nonneg R.card) hRN
  have hvertices' : ((F.recoveryBadVertices R main).card : ℝ) ≤
      (Finset.univ \ R).card + 9 * ε * Fintype.card V := by
    have h := mul_le_mul_of_nonneg_left hRN (by positivity : 0 ≤ 9 * ε)
    linarith
  have hp' : ((F.recoveryBadPairs R main).card : ℝ) ≤
      6 * ε * (Fintype.card V : ℝ)^2 :=
    hp.trans (mul_le_mul_of_nonneg_left hR2 (by positivity : 0 ≤ 6 * ε))
  calc
    _ ≤ ((F.recoveryBadVertices R main).card : ℝ) * (Fintype.card V : ℝ)^2 +
        ((F.recoveryBadPairs R main).card : ℝ) * Fintype.card V := by
      exact_mod_cast F.recovery_bad_edge_count hH h4 R main
    _ ≤ ((Finset.univ \ R).card + 9 * ε * Fintype.card V) * (Fintype.card V : ℝ)^2 +
        (6 * ε * (Fintype.card V : ℝ)^2) * Fintype.card V :=
      add_le_add (mul_le_mul_of_nonneg_right hvertices' (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hp' hn)
    _ = _ := by ring

theorem recovery_bad_edge_fraction_of_budgets
    (hH : H.Cancellative) (h4 : F.graph.CliqueFree 4) (hN : 0 < Fintype.card V)
    (R : Finset V) (main : Fin 3) {ε : ℝ} (hε : 0 ≤ ε)
    (hcore : ((Finset.univ \ Finset.univ.biUnion (F.corePart R)).card : ℝ) ≤
      (Finset.univ \ R).card + 3 * ε * R.card)
    (hflip : ∀ i : Fin 3, i ≠ main →
      ((F.flippedPart R i).card : ℝ) ≤ 3 * ε * R.card)
    (hpairs : ∀ i : Fin 3, i ≠ main →
      ((missingOrderedPairs F.graph (F.normalPart R main) (F.normalPart R i)).card : ℝ) ≤
        3 * ε * (R.card : ℝ)^2) :
    ((H.edges \ (tripartiteGraph (F.recoveryLabel R main)).edges).card : ℝ) /
        (Fintype.card V : ℝ)^3 ≤
      ((Finset.univ \ R).card : ℝ) / Fintype.card V + 15 * ε := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  calc
    _ ≤ (((Finset.univ \ R).card : ℝ) * (Fintype.card V : ℝ)^2 +
        15 * ε * (Fintype.card V : ℝ)^3) / (Fintype.card V : ℝ)^3 :=
      div_le_div_of_nonneg_right
        (F.recovery_bad_edge_count_of_budgets hH h4 R main hε hcore hflip hpairs) (by positivity)
    _ = _ := by field_simp

end SingletonTransfer.KGraph.CancellativeColorFrame
