module

public import SingletonTransfer.Reduced.CoordinateDensity
public import SingletonTransfer.Reduced.RoundProfiles
public import SingletonTransfer.Reduced.ConditionalSamplingBounds

/-!
# The two invariants for minimum-degree contraction

At each admissible mixed-round profile, almost every original color has
the desired degree, and every already sampled occurrence has that degree.
The total loss grows only with the fixed number of rounds.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

open Reduced.Sampling Reduced.Rounds SamplingProbability

universe u
variable {k t : ℕ} {I : Type u} [LinearOrder I]

attribute [local instance] Classical.propDecidable

def coordinateBadFraction (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (e : Face k I) (ν : Fin k → ℕ) (i : Fin k) (b : ℝ) : ℝ :=
  finiteProb (fun a => R.mixedCoordinateDegree σ e ν i a < b)

def CoordinateRoundInvariant (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (d δ η : ℝ) (j : ℕ) (Q : Finset I) : Prop :=
  ∀ e : Face k I, e.val ⊆ Q → ∀ ν : Fin k → ℕ, Admissible j ν →
    (∀ i, ν i = 0 → R.coordinateBadFraction σ e ν i (d - j * δ) ≤ j * η) ∧
    (∀ i, ν i ≠ 0 → ∀ a : Fin t,
      d - j * δ ≤ R.mixedCoordinateDegree σ e ν i
        (σ (ν i - 1) (KGraph.faceTuple e.val e.property i) a))

theorem CoordinateRoundInvariant.mono {R : ReducedGraph k I} {σ : R.RoundSamples t}
    {d δ η : ℝ} {j : ℕ} {Q M : Finset I}
    (h : R.CoordinateRoundInvariant σ d δ η j Q) (hMQ : M ⊆ Q) :
    R.CoordinateRoundInvariant σ d δ η j M :=
  fun e he ν hν => h e (he.trans hMQ) ν hν

theorem CoordinateDense.coordinateRoundInvariant_zero {R : ReducedGraph k I}
    {d : ℝ} (hR : R.CoordinateDense d) (σ : R.RoundSamples t)
    (δ η : ℝ) (Q : Finset I) : R.CoordinateRoundInvariant σ d δ η 0 Q := by
  intro e _ ν hν
  have hz : ν = fun _ => 0 := funext (fun i => Nat.eq_zero_of_le_zero (hν.1 i))
  subst ν
  constructor
  · intro i _
    have hn (a : Fin (R.size (KGraph.faceTuple e.val e.property i))) :
        ¬ R.mixedCoordinateDegree σ e (fun _ => 0) i a < d :=
      not_lt.mpr (hR e i a)
    simp only [coordinateBadFraction, Nat.cast_zero, zero_mul, sub_zero,
      finiteProb, hn, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div, le_refl]
  · intro i hi
    exact (hi rfl).elim

theorem coordinateBadFraction_mono (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (e : Face k I) (ν : Fin k → ℕ) (i : Fin k) {b b' : ℝ} (hbb : b' ≤ b) :
    R.coordinateBadFraction σ e ν i b' ≤ R.coordinateBadFraction σ e ν i b :=
  finiteProb_mono (fun _ h => h.trans_le hbb)

theorem coordinateBadFraction_update_of_le (R : ReducedGraph k I)
    (σ : R.RoundSamples t) (j : ℕ) (S : ∀ X, Fin t → Fin (R.size X))
    (e : Face k I) (ν : Fin k → ℕ) (hν : ∀ i, ν i ≤ j) (i : Fin k) (b : ℝ) :
    R.coordinateBadFraction (Function.update σ j S) e ν i b =
      R.coordinateBadFraction σ e ν i b := by
  unfold coordinateBadFraction
  simp only [R.mixedCoordinateDegree_update_of_le σ j S e ν hν]

end SingletonTransfer.ReducedGraph
