module

public import SingletonTransfer.Regularity.RationalRemovalSchedules

/-! Executable finite decisions and the classical proof-side decisions
give exactly the same displayed counting schedule. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex
attribute [local instance] Classical.propDecidable

theorem rationalRankCountingParameters_tests_fin (r h : ℕ)
    (F : KGraph (r+2) (Fin h)) {ζ : ℚ} (hζ : 0 < ζ) (a : ℕ → ℕ) :
    (rationalRankCountingParameters.{0,0} r F hζ).tests a =
      rationalReducedTestCount F ζ (rationalAlphabetDensity a) := by
  exact congrArg (fun d : DecidableEq (Fin h) =>
    @rationalReducedTestCount (Fin h) (Fin.fintype h) d (r+2) F ζ (rationalAlphabetDensity a))
    (Subsingleton.elim (fun x y : Fin h => Classical.propDecidable (x=y))
      (instDecidableEqFin h))

theorem rational_sourceBound_to_counting (r h : ℕ)
    (F : KGraph (r+2) (Fin h)) {ζ : ℚ} (hζ : 0 < ζ) (U : ℕ)
    (hb : RationalRemovalSourceBound F ζ U) :
    let P := rationalRankCountingParameters.{0,0} r F hζ
    RankHostGeometry.SourceStabilizationBound.{0} r 2 h h (fun _ => 1)
      (fun a _ => P.tests a) (fun a _ _ => P.lowerError a)
      (fun _ _ => P.topError/2)
      ((P.topError^2/(2*(P.topError+1)))*(ζ : ℝ)) (ζ : ℝ) U := by
  dsimp only
  have heq : (fun a (_t : ℕ) => (rationalRankCountingParameters.{0,0} r F hζ).tests a) =
      (fun a (_t : ℕ) => rationalReducedTestCount F ζ (rationalAlphabetDensity a)) := by
    funext a _t
    exact rationalRankCountingParameters_tests_fin r h F hζ a
  rw [heq]
  exact hb

end SingletonTransfer.Regularity.ComplexPartition
