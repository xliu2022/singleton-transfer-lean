module

public import SingletonTransfer.Reduced.CoordinateRoundInvariant

/-!
# The actual two-coordinate tests for one new sampling round

Each test fixes the color whose degree is being controlled and treats the
newly sampled class as its variable. Its old average and sample average
are exactly the preceding and updated mixed coordinate degrees.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

open WeightedKernel Reduced.Sampling

universe u
variable {k t : ℕ} {I : Type u} [LinearOrder I]

attribute [local instance] Classical.propDecidable

def coordinateReplacementTest (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (e : Face k I) (ν : Fin k → ℕ) (i h : Fin k)
    (a : Fin (R.size (KGraph.faceTuple e.val e.property i)))
    (x : Fin (R.size (KGraph.faceTuple e.val e.property h))) : ℝ :=
  coordinateMean (R.mixedWeights σ e (Function.update ν h 0))
    (fun z => indicator (R.tuples e) (Function.update z i a)) h x

theorem coordinateReplacementTest_mem_Icc (R : ReducedGraph k I)
    (σ : R.RoundSamples t) (ht : 0 < t) (e : Face k I) (ν : Fin k → ℕ)
    (i h : Fin k) (a : Fin (R.size (KGraph.faceTuple e.val e.property i)))
    (x : Fin (R.size (KGraph.faceTuple e.val e.property h))) :
    R.coordinateReplacementTest σ e ν i h a x ∈ Set.Icc (0 : ℝ) 1 := by
  apply coordinateMean_mem_Icc (R.mixedWeights_probability σ ht e _)
  intro z
  simp only [indicator]
  split <;> norm_num

theorem average_coordinateReplacementTest (R : ReducedGraph k I)
    (σ : R.RoundSamples t) (ht : 0 < t) (e : Face k I) (ν : Fin k → ℕ)
    (i h : Fin k) (a : Fin (R.size (KGraph.faceTuple e.val e.property i))) :
    average (R.coordinateReplacementTest σ e ν i h a) =
      R.mixedCoordinateDegree σ e (Function.update ν h 0) i a := by
  apply average_coordinateMean_fixed (R.mixedWeights_probability σ ht e _)
  simp only [mixedWeights, Function.update_self, roundWeight]

theorem sampled_coordinateReplacementTest (R : ReducedGraph k I)
    (σ : R.RoundSamples t) (ht : 0 < t) (j : ℕ)
    (S : ∀ X, Fin t → Fin (R.size X)) (e : Face k I) (ν : Fin k → ℕ)
    (i h : Fin k) (hh : ν h = j + 1) (hrest : ∀ l, l ≠ h → ν l ≤ j)
    (a : Fin (R.size (KGraph.faceTuple e.val e.property i))) :
    average (R.coordinateReplacementTest σ e ν i h a ∘
      S (KGraph.faceTuple e.val e.property h)) =
      R.mixedCoordinateDegree (Function.update σ j S) e ν i a := by
  rw [mixedCoordinateDegree, R.mixedWeights_replace_round σ j S e ν h hh hrest]
  exact (coordinateMean_update_empirical (R.mixedWeights_probability σ ht e _)
    (indicator (R.tuples e)) i h a _).symm

/-- The test only uses the profile after its newly sampled coordinate is
set to zero. -/
theorem coordinateReplacementTest_update_zero (R : ReducedGraph k I)
    (σ : R.RoundSamples t) (e : Face k I) (ν : Fin k → ℕ)
    (i h : Fin k) (a : Fin (R.size (KGraph.faceTuple e.val e.property i))) :
    R.coordinateReplacementTest σ e (Function.update ν h 0) i h a =
      R.coordinateReplacementTest σ e ν i h a := by
  funext x
  simp only [coordinateReplacementTest, Function.update_idem]

/-- If the prescribed color belongs to the new round, its degree is
already determined by the other classes from preceding rounds. -/
theorem new_fixed_mixedCoordinateDegree (R : ReducedGraph k I)
    (σ : R.RoundSamples t) (ht : 0 < t) (j : ℕ)
    (S : ∀ X, Fin t → Fin (R.size X)) (e : Face k I) (ν : Fin k → ℕ)
    (i : Fin k) (hi : ν i = j + 1) (hrest : ∀ l, l ≠ i → ν l ≤ j)
    (a : Fin (R.size (KGraph.faceTuple e.val e.property i))) :
    R.mixedCoordinateDegree (Function.update σ j S) e ν i a =
      R.mixedCoordinateDegree σ e (Function.update ν i 0) i a := by
  rw [mixedCoordinateDegree, R.mixedWeights_replace_round σ j S e ν i hi hrest]
  exact coordinateMean_update_weight (R.mixedWeights_probability σ ht e _)
    (indicator (R.tuples e)) i a _ (isProbabilityWeight_empiricalUniform
      (X := fun l : Fin k => Fin (R.size (KGraph.faceTuple e.val e.property l)))
      i ht (S (KGraph.faceTuple e.val e.property i)))

end SingletonTransfer.ReducedGraph
