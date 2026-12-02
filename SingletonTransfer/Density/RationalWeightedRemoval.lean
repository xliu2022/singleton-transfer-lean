module

public import SingletonTransfer.Density.RationalHypergraphRemoval

/-! The arbitrary-real-weight removal tolerance is an explicit rational
function of the displayed forward hierarchy bound. -/

@[expose] public section

namespace SingletonTransfer.WeightedPartite

open Regularity Regularity.ComplexPartition

def rationalWeightedRemovalModulus {k h : ℕ} (F : KGraph k (Fin h))
    (U : ℕ) (a : ℚ) : ℚ :=
  rationalPartiteRemovalModulus F U (a/((F.edges.card : ℚ)+1))/2

theorem rationalWeightedRemovalModulus_pos {k h : ℕ} (F : KGraph k (Fin h))
    {U : ℕ} (hU : 0 < U) (hh : 0 < h) {a : ℚ} (ha : 0 < a) :
    0 < rationalWeightedRemovalModulus F U a :=
  half_pos (rationalPartiteRemovalModulus_pos F hU hh (div_pos ha (by positivity)))

noncomputable section

theorem weightedRemovalAt_of_rational_sourceBound (r h : ℕ)
    (F : KGraph (r+2) (Fin h)) (hF : F.edges.Nonempty)
    {a : ℚ} (ha : 0 < a) {U : ℕ} (hU : 0 < U)
    (hbound : RationalRemovalSourceBound F
      (rationalRemovalScale (r+2) h (a/((F.edges.card : ℚ)+1))) U) :
    WeightedRemovalAt F (a : ℝ) (rationalWeightedRemovalModulus F U a : ℝ) := by
  have hh : 0 < h := by
    obtain ⟨X,hX⟩ := hF
    have hc := Finset.card_le_univ X
    rw [F.uniform X hX, Fintype.card_fin] at hc
    omega
  let b : ℚ := a/((F.edges.card : ℚ)+1)
  have hb : 0 < b := div_pos ha (by positivity)
  have heq : (b : ℝ) = (a : ℝ)/((F.edges.card : ℝ)+1) := by
    simp only [b, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  have hpartite := KGraph.partiteRemovalAt_of_rational_sourceBound r h F hF hb hU hbound
  rw [heq] at hpartite
  have ht := weightedRemovalAt_of_partiteRemovalAt F hF
    (Rat.cast_pos.mpr (rationalPartiteRemovalModulus_pos F hU hh hb)) hpartite
  have hmodulus : (rationalWeightedRemovalModulus F U a : ℝ) =
      (rationalPartiteRemovalModulus F U b : ℝ)/2 := by
    simp only [rationalWeightedRemovalModulus, Rat.cast_div, Rat.cast_ofNat, b]
  rw [hmodulus]
  exact ht

end
end SingletonTransfer.WeightedPartite
