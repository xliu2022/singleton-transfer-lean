module

public import SingletonTransfer.Reduced.Projection
public import SingletonTransfer.Reduced.Extensions
public import SingletonTransfer.Reduced.SamplingProducts
public import SingletonTransfer.Weighted.BoxMean

/-!
# Mixed densities of sampled reduced classes

Round label zero denotes the full original class with uniform weight. Label
`j+1` denotes the empirical distribution of the list selected in round `j`.
The density of a mixed constituent is the actual product mean of its edge
indicator. Replacing one positive round at a single coordinate is exactly
the finite sample average of the old conditional density.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

universe u

open scoped BigOperators
open WeightedKernel Reduced.Sampling

variable {k t : ℕ} {I : Type u} [LinearOrder I]

attribute [local instance] Classical.propDecidable

/-- A sequence of labelled sample lists in every original face class. -/
abbrev RoundSamples (R : ReducedGraph k I) (t : ℕ) :=
  ℕ → ∀ X, Fin t → Fin (R.size X)

/-- Zero is the full original class; a successor labels its sampled round. -/
def roundWeight (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (j : ℕ) (X : Face (k - 1) I) : Fin (R.size X) → ℝ :=
  match j with
  | 0 => uniformWeight (Fin (R.size X))
  | l + 1 => Palette.pushWeight (σ l X) (uniformWeight (Fin t))

/-- The product factors for one mixed-round constituent. -/
def mixedWeights (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (e : Face k I) (ν : Fin k → ℕ) :
    ∀ i : Fin k, Fin (R.size (KGraph.faceTuple e.val e.property i)) → ℝ :=
  fun i => R.roundWeight σ (ν i) (KGraph.faceTuple e.val e.property i)

/-- The actual product density of the original relation at a round profile. -/
def mixedDensity (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (e : Face k I) (ν : Fin k → ℕ) : ℝ :=
  mean (piWeight (R.mixedWeights σ e ν)) (indicator (R.tuples e))

theorem roundWeight_probability (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (ht : 0 < t) (j : ℕ) (X : Face (k - 1) I) :
    Palette.IsProbabilityWeight (R.roundWeight σ j X) := by
  cases j with
  | zero =>
    let : NeZero (R.size X) := ⟨Nat.ne_of_gt (R.size_pos X)⟩
    exact isProbabilityWeight_uniformWeight
  | succ j =>
    let : NeZero t := ⟨Nat.ne_of_gt ht⟩
    exact isProbabilityWeight_uniformWeight.pushWeight (σ j X)

theorem mixedWeights_probability (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (ht : 0 < t) (e : Face k I) (ν : Fin k → ℕ) :
    ∀ i, Palette.IsProbabilityWeight (R.mixedWeights σ e ν i) :=
  fun i => R.roundWeight_probability σ ht (ν i) _

theorem mixedDensity_nonneg (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (ht : 0 < t) (e : Face k I) (ν : Fin k → ℕ) :
    0 ≤ R.mixedDensity σ e ν := by
  apply mean_nonneg (piWeight_nonneg (fun i => (R.mixedWeights_probability σ ht e ν i).1))
  intro a
  simp only [indicator]
  split <;> norm_num

/-- The all-zero profile recovers the ordinary constituent density. -/
theorem mixedDensity_zero (R : ReducedGraph k I) (σ : R.RoundSamples t) (e : Face k I) :
    R.mixedDensity σ e (fun _ => 0) =
      ((R.tuples e).card : ℝ) /
        ∏ i : Fin k, (R.size (KGraph.faceTuple e.val e.property i) : ℝ) := by
  change mean (piWeight (fun i =>
    uniformWeight (Fin (R.size (KGraph.faceTuple e.val e.property i)))))
    (indicator (R.tuples e)) = _
  simpa only [Fintype.card_fin] using mean_pi_uniform_indicator (R.tuples e)

theorem UniformDense.mixed_zero_lower {R : ReducedGraph k I} {d : ℝ}
    (hR : R.UniformDense d) (σ : R.RoundSamples t) (e : Face k I) :
    d ≤ R.mixedDensity σ e (fun _ => 0) := by
  rw [mixedDensity_zero]
  apply (le_div_iff₀ ?_).mpr (hR e)
  exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (R.size_pos _)

/-- Updating a future sample leaves all earlier round weights unchanged. -/
theorem roundWeight_update_of_le (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (j : ℕ) (S : ∀ X, Fin t → Fin (R.size X)) {l : ℕ} (hl : l ≤ j)
    (X : Face (k - 1) I) :
    R.roundWeight (Function.update σ j S) l X = R.roundWeight σ l X := by
  cases l with
  | zero => rfl
  | succ l =>
    have hne : l ≠ j := by omega
    simp only [roundWeight, Function.update_of_ne hne]

theorem mixedDensity_update_of_le (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (j : ℕ) (S : ∀ X, Fin t → Fin (R.size X)) (e : Face k I)
    (ν : Fin k → ℕ) (hν : ∀ i, ν i ≤ j) :
    R.mixedDensity (Function.update σ j S) e ν = R.mixedDensity σ e ν := by
  have hweights : R.mixedWeights (Function.update σ j S) e ν =
      R.mixedWeights σ e ν := by
    funext i
    exact R.roundWeight_update_of_le σ j S (hν i) _
  simp only [mixedDensity, hweights]

/-- When exactly one coordinate uses the new round, its product weight is
obtained by changing that coordinate of the old zero-coordinate profile. -/
theorem mixedWeights_replace_round (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (j : ℕ) (S : ∀ X, Fin t → Fin (R.size X)) (e : Face k I)
    (ν : Fin k → ℕ) (i : Fin k) (hi : ν i = j + 1)
    (hrest : ∀ l, l ≠ i → ν l ≤ j) :
    R.mixedWeights (Function.update σ j S) e ν =
      Function.update (R.mixedWeights σ e (Function.update ν i 0)) i
        (Palette.pushWeight (S (KGraph.faceTuple e.val e.property i))
          (uniformWeight (Fin t))) := by
  funext l
  by_cases hli : l = i
  · subst l
    simp only [mixedWeights, hi, roundWeight, Function.update_self]
  · rw [Function.update_of_ne hli]
    change R.roundWeight (Function.update σ j S) (ν l) _ =
      R.roundWeight σ (Function.update ν i 0 l) _
    rw [Function.update_of_ne hli]
    exact R.roundWeight_update_of_le σ j S (hrest l hli) _

/-- The old conditional density has mean equal to the profile with a full
original class in the distinguished coordinate. -/
theorem average_conditional_zero (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (ht : 0 < t) (e : Face k I) (ν : Fin k → ℕ) (i : Fin k) :
    average (coordinateMean (R.mixedWeights σ e (Function.update ν i 0))
      (indicator (R.tuples e)) i) =
        R.mixedDensity σ e (Function.update ν i 0) := by
  rw [average_eq_mean]
  have h := mean_coordinateMean
    (R.mixedWeights_probability σ ht e (Function.update ν i 0))
    (indicator (R.tuples e)) i
  simpa only [mixedWeights, Function.update_self, roundWeight, mixedDensity] using h

/-- The new mixed density is the finite sample average tested by the
simultaneous sampling lemma. -/
theorem mixedDensity_replace_round (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (ht : 0 < t) (j : ℕ) (S : ∀ X, Fin t → Fin (R.size X)) (e : Face k I)
    (ν : Fin k → ℕ) (i : Fin k) (hi : ν i = j + 1)
    (hrest : ∀ l, l ≠ i → ν l ≤ j) :
    R.mixedDensity (Function.update σ j S) e ν =
      average (coordinateMean (R.mixedWeights σ e (Function.update ν i 0))
        (indicator (R.tuples e)) i ∘ S (KGraph.faceTuple e.val e.property i)) := by
  rw [mixedDensity, mixedWeights_replace_round R σ j S e ν i hi hrest]
  exact mean_pi_update_empirical
    (R.mixedWeights_probability σ ht e (Function.update ν i 0)) _ _ _

end SingletonTransfer.ReducedGraph
