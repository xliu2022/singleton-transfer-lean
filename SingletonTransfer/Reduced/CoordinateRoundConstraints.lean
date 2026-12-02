module

public import SingletonTransfer.Reduced.CoordinateReplacementTests
public import SingletonTransfer.Reduced.CoordinateSamplingBudget

/-!
# The finite local constraints in a coordinate-degree sampling round

Only finitely many round profiles and old sample occurrences are tested.
The family of original colors enters through a relative exceptional-color
fraction, so the same failure budget works for all class sizes.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

open Reduced.Sampling Reduced.Rounds SamplingProbability

universe u
variable {r t : ℕ} {I : Type u} [LinearOrder I]

attribute [local instance] Classical.propDecidable

abbrev CoordinateRoundProfile (r : ℕ) := Fin 3 → Fin (r + 1)

def coordinateRoundOldTest (R : ReducedGraph 3 I) (σ : R.RoundSamples t)
    (e : Face 3 I) (h : Fin 3) (a : Fin 3 × (CoordinateRoundProfile r × Fin t)) :
    Fin (R.size (KGraph.faceTuple e.val e.property h)) → ℝ :=
  R.coordinateReplacementTest σ e (fun i => (a.2.1 i).val) a.1 h
    (σ ((a.2.1 a.1).val - 1) (KGraph.faceTuple e.val e.property a.1) a.2.2)

def coordinateRoundColorTest (R : ReducedGraph 3 I) (σ : R.RoundSamples t)
    (e : Face 3 I) (h : Fin 3) (a : Fin 3 × CoordinateRoundProfile r) :
    Fin (R.size (KGraph.faceTuple e.val e.property a.1)) →
      Fin (R.size (KGraph.faceTuple e.val e.property h)) → ℝ :=
  R.coordinateReplacementTest σ e (fun i => (a.2 i).val) a.1 h

def coordinateRoundForbidden (R : ReducedGraph 3 I) (σ : R.RoundSamples t)
    (j : ℕ) (d δ : ℝ) (e : Face 3 I) (h : Fin 3)
    (a : CoordinateRoundProfile r) (c : Fin (R.size (KGraph.faceTuple e.val e.property h))) : Prop :=
  Admissible j (fun i => (a i).val) ∧ (a h).val = 0 ∧
    R.mixedCoordinateDegree σ e (fun i => (a i).val) h c < d - j * δ

def LocalCoordinateRoundGood (R : ReducedGraph 3 I) (σ : R.RoundSamples t)
    (r j : ℕ) (d δ η : ℝ) (e : Face 3 I) (h : Fin 3)
    (S : Fin t → Fin (R.size (KGraph.faceTuple e.val e.property h))) : Prop :=
  ConditionalSampleGood (R.coordinateRoundOldTest (r := r) σ e h)
    (R.coordinateRoundColorTest (r := r) σ e h)
    (R.coordinateRoundForbidden (r := r) σ j d δ e h) δ η S

/-- The genuine local round failure has at most one ninth of all samples. -/
theorem localCoordinateRoundGood_bad_card_le (R : ReducedGraph 3 I)
    (σ : R.RoundSamples t) (ht : 0 < t) {j : ℕ} (hjr : j ≤ r)
    {d δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hbudget : coordinateSamplingBudget r t δ η) (e : Face 3 I) (h : Fin 3)
    (hprior : ∀ ν, Admissible j ν → ν h = 0 →
      R.coordinateBadFraction σ e ν h (d - j * δ) ≤ j * η) :
    9 * (Finset.univ.filter (fun S : Fin t → Fin (R.size (KGraph.faceTuple e.val e.property h)) =>
      ¬ R.LocalCoordinateRoundGood σ r j d δ η e h S)).card ≤
        Fintype.card (Fin t → Fin (R.size (KGraph.faceTuple e.val e.property h))) := by
  let : ∀ X : Face 2 I, Nonempty (Fin (R.size X)) := fun X => ⟨⟨0, R.size_pos X⟩⟩
  apply conditionalSampleGood_bad_card_le
    (R.coordinateRoundOldTest σ e h) (R.coordinateRoundColorTest σ e h)
    (R.coordinateRoundForbidden σ j d δ e h)
    (fun _ _ => R.coordinateReplacementTest_mem_Icc σ ht _ _ _ _ _ _)
    (fun _ _ _ => R.coordinateReplacementTest_mem_Icc σ ht _ _ _ _ _ _)
    ht hδ hη (β := (r : ℝ) * η)
  · intro a
    by_cases hvalid : Admissible j (fun i => (a i).val) ∧ (a h).val = 0
    · have h := hprior (fun i => (a i).val) hvalid.1 hvalid.2
      exact (finiteProb_mono (fun _ hv => hv.2.2)).trans (h.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjr) hη.le))
    · have hempty (c : Fin (R.size (KGraph.faceTuple e.val e.property h))) :
          ¬ R.coordinateRoundForbidden σ j d δ e h a c :=
        fun hc => hvalid ⟨hc.1, hc.2.1⟩
      simp only [finiteProb, hempty, Finset.filter_false, Finset.card_empty,
        Nat.cast_zero, zero_div]
      exact mul_nonneg (Nat.cast_nonneg r) hη.le
  · simpa only [coordinateSamplingBudget, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      mul_assoc] using hbudget

end SingletonTransfer.ReducedGraph
