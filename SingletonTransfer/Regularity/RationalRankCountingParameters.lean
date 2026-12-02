module

public import SingletonTransfer.Regularity.RationalFixedBoundaryCounting
public import SingletonTransfer.Regularity.RankCountingParameters

/-! The genuine counted lift packaged with displayed rational schedules.
The numerical functions are executable; casting them into the existing
real-valued geometry interface introduces no choices of parameters. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices FacePartition

universe u v
attribute [local instance] Classical.propDecidable

variable {J : Type u} [Fintype J] [LinearOrder J]

/-- Explicit rational strong-counting parameters for every actual alphabet. -/
def rationalRankCountingParameters (r : ℕ) (F : KGraph (r+2) J)
    {τ : ℚ} (hτ : 0 < τ) : RankCountingParameters.{u,v} r F (τ : ℝ) where
  topError := rationalTopTolerance F.edges.card τ
  topError_pos := Rat.cast_pos.mpr (rationalTopTolerance_pos F.edges.card hτ)
  lowerError a := rationalReducedLowerTolerance (J := J) (r+2) (rationalAlphabetDensity a)
  lowerError_pos a := Rat.cast_pos.mpr (rationalReducedLowerTolerance_pos (r+2) a)
  tests a := rationalReducedTestCount F τ (rationalAlphabetDensity a)
  tests_pos _ := rationalCommonTestCount_pos _ _ _ _
  cutoff a := rationalReducedCountingCutoff F τ (rationalAlphabetDensity a)
  cutoff_pos _ := rationalTypedCountingCutoff_pos _ _
  count a n ha1 ha hn I _ _ V _ _ _ hsize P hsurj G hreg hfull p haTop e :=
    rational_fixedBoundary_counting r F hτ a ha1 ha n hn I V hsize P hsurj G
      hreg hfull p haTop e

end SingletonTransfer.Regularity.ComplexPartition
