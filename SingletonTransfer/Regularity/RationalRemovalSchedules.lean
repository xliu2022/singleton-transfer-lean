module

public import SingletonTransfer.Regularity.RationalRankCountingParameters
public import SingletonTransfer.Regularity.RationalCopyBudget
public import SingletonTransfer.Regularity.SourceStabilizationBound

/-! Rational deletion budgets and the exact forward source bound needed
by the computable removal modulus. -/

@[expose] public section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

/-- Share the edge deletion budget among collisions, sparse cells, source
edits and discarded vertices. -/
def rationalRemovalScale (k h : ℕ) (ε : ℚ) : ℚ :=
  min (ε / (((k : ℚ)+2)*(h : ℚ)^k)) (1/(4*(h : ℚ)))

theorem rationalRemovalScale_pos (k : ℕ) {h : ℕ} (hh : 0 < h)
    {ε : ℚ} (hε : 0 < ε) : 0 < rationalRemovalScale k h ε := by
  unfold rationalRemovalScale
  exact lt_min (div_pos hε (by positivity)) (by positivity)

theorem rationalRemovalScale_parent (k : ℕ) {h : ℕ} (hh : 0 < h) (ε : ℚ) :
    rationalRemovalScale k h ε*(h : ℚ) ≤ 1/4 := by
  have hb := (le_div_iff₀ (by positivity : (0 : ℚ) < 4*h)).mp
    (min_le_right (ε / (((k : ℚ)+2)*(h : ℚ)^k)) (1/(4*(h : ℚ))))
  change rationalRemovalScale k h ε*(4*h) ≤ 1 at hb
  nlinarith only [hb]

theorem rationalRemovalScale_le_half (k : ℕ) {h : ℕ} (hh : 0 < h)
    {ε : ℚ} (hε : 0 < ε) : rationalRemovalScale k h ε ≤ 1/2 := by
  have hp := rationalRemovalScale_parent k hh ε
  have hz := rationalRemovalScale_pos k hh hε
  have hh1 : (1 : ℚ) ≤ h := Nat.one_le_cast.mpr hh
  have hm := mul_le_mul_of_nonneg_left hh1 hz.le
  nlinarith only [hm, hp]

theorem rationalRemovalScale_budget (k : ℕ) {h : ℕ} (hh : 0 < h) (ε : ℚ) :
    ((k : ℚ)+2)*rationalRemovalScale k h ε*(h : ℚ)^k ≤ ε := by
  have hb := (le_div_iff₀ (by positivity : (0 : ℚ) < ((k : ℚ)+2)*(h : ℚ)^k)).mp
    (min_le_left (ε / (((k : ℚ)+2)*(h : ℚ)^k)) (1/(4*(h : ℚ))))
  change rationalRemovalScale k h ε*(((k : ℚ)+2)*(h : ℚ)^k) ≤ ε at hb
  nlinarith only [hb]

/-- The concrete source perturbation allowance from the top error. -/
def rationalRemovalPerturbation (e : ℕ) (ζ : ℚ) : ℚ :=
  (rationalTopTolerance e ζ)^2/(2*(rationalTopTolerance e ζ+1))

def rationalRemovalSourceError (e : ℕ) (ζ : ℚ) : ℚ :=
  rationalRemovalPerturbation e ζ*ζ

theorem rationalRemovalPerturbation_pos (e : ℕ) {ζ : ℚ} (hζ : 0 < ζ) :
    0 < rationalRemovalPerturbation e ζ := by
  have ht := rationalTopTolerance_pos e hζ
  unfold rationalRemovalPerturbation
  positivity

theorem rationalRemovalSourceError_pos (e : ℕ) {ζ : ℚ} (hζ : 0 < ζ) :
    0 < rationalRemovalSourceError e ζ :=
  mul_pos (rationalRemovalPerturbation_pos e hζ) hζ

/-- Once the forward complexity is displayed, the copy tolerance is an
ordinary executable rational number. -/
def rationalPartiteRemovalModulus {k h : ℕ} (F : KGraph k (Fin h)) (U : ℕ) (ε : ℚ) : ℚ :=
  rationalOriginalHostCopyCoefficient F U (rationalRemovalScale k h ε)/2

theorem rationalPartiteRemovalModulus_pos {k h : ℕ} (F : KGraph k (Fin h))
    {U : ℕ} (hU : 0 < U) (hh : 0 < h) {ε : ℚ} (hε : 0 < ε) :
    0 < rationalPartiteRemovalModulus F U ε :=
  half_pos (rationalOriginalHostCopyCoefficient_pos F hU
    (rationalRemovalScale_pos k hh hε))

noncomputable section
attribute [local instance] Classical.propDecidable

/-- This is precisely the source contract used by the rational removal
proof. Its only uncomputed value is the displayed forward bound `U`. -/
def RationalRemovalSourceBound {r h : ℕ} (F : KGraph (r+2) (Fin h)) (ζ : ℚ) (U : ℕ) : Prop :=
  RankHostGeometry.SourceStabilizationBound.{0} r 2 h h (fun _ => 1)
    (fun a _ => rationalReducedTestCount F ζ (rationalAlphabetDensity a))
    (fun a _ _ => (rationalReducedLowerTolerance (J := Fin h) (r+2)
      (rationalAlphabetDensity a) : ℝ))
    (fun _ _ => (rationalTopTolerance F.edges.card ζ : ℝ)/2)
    (((rationalTopTolerance F.edges.card ζ : ℝ)^2 /
      (2*((rationalTopTolerance F.edges.card ζ : ℝ)+1)))*(ζ : ℝ))
    (ζ : ℝ) U

end
end SingletonTransfer.Regularity.ComplexPartition
