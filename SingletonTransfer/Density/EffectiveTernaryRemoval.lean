module

public import SingletonTransfer.Regularity.RationalRankOneSourceBound
public import SingletonTransfer.Density.RationalWeightedRemoval

/-! Computable rational partite and real-weight removal moduli for every
finite ternary hypergraph. The original-host hierarchy bound is discharged
by its actual executable construction and energy iteration. -/

@[expose] public section

namespace SingletonTransfer
open Regularity Regularity.ComplexPartition Regularity.PartiteComplex

namespace KGraph

def effectiveTernaryRemovalSourceBound {h : ℕ} (F : KGraph 3 (Fin h)) (ζ : ℚ) : ℕ :=
  RankHostGeometry.rationalRankOneSourceBound 2 h h (fun _ => 1)
    (rationalRemovalSourceError F.edges.card ζ) ζ
    (fun a _ => rationalReducedTestCount F ζ (rationalAlphabetDensity a))
    (fun a _ _ => rationalReducedLowerTolerance (J := Fin h) 3 (rationalAlphabetDensity a))
    (fun _ _ => rationalTopTolerance F.edges.card ζ/2)

def effectiveTernaryPartiteRemovalModulus {h : ℕ} (F : KGraph 3 (Fin h)) (ε : ℚ) : ℚ :=
  rationalPartiteRemovalModulus F
    (effectiveTernaryRemovalSourceBound F (rationalRemovalScale 3 h ε)) ε

end KGraph
namespace WeightedPartite

def effectiveTernaryWeightedRemovalModulus {h : ℕ} (F : KGraph 3 (Fin h)) (a : ℚ) : ℚ :=
  rationalWeightedRemovalModulus F
    (KGraph.effectiveTernaryRemovalSourceBound F
      (rationalRemovalScale 3 h (a/((F.edges.card : ℚ)+1)))) a

end WeightedPartite

namespace KGraph

noncomputable section
attribute [local instance] Classical.propDecidable

theorem effectiveTernaryRemovalSourceBound_spec {h : ℕ} (F : KGraph 3 (Fin h))
    (hh : 0 < h) {ζ : ℚ} (hζ : 0 < ζ) :
    0 < effectiveTernaryRemovalSourceBound F ζ ∧
      RationalRemovalSourceBound F ζ (effectiveTernaryRemovalSourceBound F ζ) := by
  have hs := RankHostGeometry.rationalRankOneSourceBound_spec.{0}
    2 h h (fun _ => 1) (by decide) hh
    (rationalRemovalSourceError_pos F.edges.card hζ) hζ
    (fun a _ => rationalReducedTestCount F ζ (rationalAlphabetDensity a))
    (fun a _ => rationalCommonTestCount_pos _ _ _ _)
    (fun a _ _ => rationalReducedLowerTolerance (J := Fin h) 3 (rationalAlphabetDensity a))
    (fun a _ _ => rationalReducedLowerTolerance_pos 3 a)
    (fun _ _ => rationalTopTolerance F.edges.card ζ/2)
    (fun _ _ => half_pos (rationalTopTolerance_pos F.edges.card hζ))
  simpa only [effectiveTernaryRemovalSourceBound, RationalRemovalSourceBound,
    rationalRemovalSourceError, rationalRemovalPerturbation, Rat.cast_div,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat] using hs

theorem effectiveTernaryPartiteRemovalModulus_pos {h : ℕ} (F : KGraph 3 (Fin h))
    (hh : 0 < h) {ε : ℚ} (hε : 0 < ε) :
    0 < effectiveTernaryPartiteRemovalModulus F ε :=
  rationalPartiteRemovalModulus_pos F
    (effectiveTernaryRemovalSourceBound_spec F hh (rationalRemovalScale_pos 3 hh hε)).1 hh hε

/-- The displayed rational number gives genuine removal of actual crossing
partite copies. No supplied hierarchy or regularity bound is required. -/
theorem effectiveTernaryPartiteRemovalModulus_spec {h : ℕ} (F : KGraph 3 (Fin h))
    (hF : F.edges.Nonempty) {ε : ℚ} (hε : 0 < ε) :
    PartiteRemovalAt F (ε : ℝ) (effectiveTernaryPartiteRemovalModulus F ε : ℝ) := by
  have hh : 0 < h := by
    obtain ⟨X,hX⟩ := hF
    have hc := Finset.card_le_univ X
    rw [F.uniform X hX, Fintype.card_fin] at hc
    omega
  obtain ⟨hU, hsource⟩ := effectiveTernaryRemovalSourceBound_spec F hh
    (rationalRemovalScale_pos 3 hh hε)
  exact partiteRemovalAt_of_rational_sourceBound 1 h F hF hε hU hsource

end
end KGraph
namespace WeightedPartite

noncomputable section
attribute [local instance] Classical.propDecidable

theorem effectiveTernaryWeightedRemovalModulus_pos {h : ℕ} (F : KGraph 3 (Fin h))
    (hh : 0 < h) {a : ℚ} (ha : 0 < a) :
    0 < effectiveTernaryWeightedRemovalModulus F a :=
  rationalWeightedRemovalModulus_pos F
    (KGraph.effectiveTernaryRemovalSourceBound_spec F hh
      (rationalRemovalScale_pos 3 hh (div_pos ha (by positivity)))).1 hh ha

/-- The same computable modulus works for arbitrary finite real probability
weights and actual partite edge relations. -/
theorem effectiveTernaryWeightedRemovalModulus_spec {h : ℕ} (F : KGraph 3 (Fin h))
    (hF : F.edges.Nonempty) {a : ℚ} (ha : 0 < a) :
    WeightedRemovalAt F (a : ℝ) (effectiveTernaryWeightedRemovalModulus F a : ℝ) := by
  have hh : 0 < h := by
    obtain ⟨X,hX⟩ := hF
    have hc := Finset.card_le_univ X
    rw [F.uniform X hX, Fintype.card_fin] at hc
    omega
  let b : ℚ := a/((F.edges.card : ℚ)+1)
  have hb : 0 < b := div_pos ha (by positivity)
  let U := KGraph.effectiveTernaryRemovalSourceBound F (rationalRemovalScale 3 h b)
  obtain ⟨hU,hsource⟩ := KGraph.effectiveTernaryRemovalSourceBound_spec F hh
    (rationalRemovalScale_pos 3 hh hb)
  change WeightedRemovalAt F (a : ℝ) (rationalWeightedRemovalModulus F U a : ℝ)
  exact weightedRemovalAt_of_rational_sourceBound 1 h F hF ha (U := U) hU hsource

end
end WeightedPartite
end SingletonTransfer
