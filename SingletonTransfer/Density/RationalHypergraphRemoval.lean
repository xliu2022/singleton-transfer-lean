module

public import SingletonTransfer.Regularity.RationalCountingInstances
public import SingletonTransfer.Density.CountingHypergraphRemoval

/-! The genuine cleaning/counting proof with an explicit rational copy
modulus, given the displayed forward source-complexity bound. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Regularity Regularity.ComplexPartition Regularity.PartiteComplex
attribute [local instance] Classical.propDecidable

theorem partiteRemovalAt_of_rational_sourceBound (r h : ℕ)
    (F : KGraph (r+2) (Fin h)) (hF : F.edges.Nonempty)
    {ε : ℚ} (hε : 0 < ε) {U : ℕ} (hU : 0 < U)
    (hbound : RationalRemovalSourceBound F (rationalRemovalScale (r+2) h ε) U) :
    PartiteRemovalAt F (ε : ℝ) (rationalPartiteRemovalModulus F U ε : ℝ) := by
  have hh : 0 < h := by
    obtain ⟨X, hX⟩ := hF
    have hc := Finset.card_le_univ X
    rw [F.uniform X hX, Fintype.card_fin] at hc
    omega
  let ζQ : ℚ := rationalRemovalScale (r+2) h ε
  have hζQ : 0 < ζQ := rationalRemovalScale_pos (r+2) hh hε
  have hζparent : (ζQ : ℝ)*(h : ℝ) ≤ 1/4 := by
    have hQ : ζQ*(h : ℚ) ≤ 1/4 := rationalRemovalScale_parent (r+2) hh ε
    have hR : ((ζQ*(h : ℚ) : ℚ) : ℝ) ≤ ((1/4 : ℚ) : ℝ) := Rat.cast_le.mpr hQ
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] using hR
  have hζbudget : (((r+2 : ℕ) : ℝ)+2)*(ζQ : ℝ)*(h : ℝ)^(r+2) ≤ (ε : ℝ) := by
    have hQ : (((r+2 : ℕ) : ℚ)+2)*ζQ*(h : ℚ)^(r+2) ≤ ε :=
      rationalRemovalScale_budget (r+2) hh ε
    have hR : (((((r+2 : ℕ) : ℚ)+2)*ζQ*(h : ℚ)^(r+2) : ℚ) : ℝ) ≤ (ε : ℝ) :=
      Rat.cast_le.mpr hQ
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_ofNat,
      Rat.cast_pow] using hR
  have ht := partiteRemovalAt_of_counting_sourceBound r h F hF
    (Rat.cast_pos.mpr hζQ) hζparent hζbudget
    (rationalRankCountingParameters.{0,0} r F hζQ) hU
    (rational_sourceBound_to_counting r h F hζQ U hbound)
  have heq : (rationalPartiteRemovalModulus F U ε : ℝ) =
      originalHostCopyCoefficient F U (ζQ : ℝ)/2 := by
    simp only [rationalPartiteRemovalModulus, Rat.cast_div, Rat.cast_ofNat,
      rationalOriginalHostCopyCoefficient_cast, ζQ]
  rw [heq]
  exact ht

end SingletonTransfer.KGraph
