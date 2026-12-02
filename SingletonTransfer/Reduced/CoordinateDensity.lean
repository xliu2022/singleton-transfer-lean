module

public import SingletonTransfer.Reduced.MixedRounds
public import SingletonTransfer.Weighted.CoordinateSampling
public import SingletonTransfer.Palette.CoordinateDegreePushforward

/-!
# Minimum coordinate degree in actual reduced constituents

Every color in every constituent has the specified degree against the
independent uniform choices from the other face classes. Mixed-round
degrees use the same actual relation and the empirical class weights.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u
variable {k t s : ℕ} {I : Type u} [LinearOrder I]

attribute [local instance] Classical.propDecidable

def coordinateDegree (R : ReducedGraph k I) (e : Face k I)
    (i : Fin k) (a : Fin (R.size (KGraph.faceTuple e.val e.property i))) : ℝ :=
  coordinateMean (fun j => uniformWeight (Fin (R.size (KGraph.faceTuple e.val e.property j))))
    (indicator (R.tuples e)) i a

def CoordinateDense (R : ReducedGraph k I) (d : ℝ) : Prop :=
  ∀ e i a, d ≤ R.coordinateDegree e i a

def mixedCoordinateDegree (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (e : Face k I) (ν : Fin k → ℕ) (i : Fin k)
    (a : Fin (R.size (KGraph.faceTuple e.val e.property i))) : ℝ :=
  coordinateMean (R.mixedWeights σ e ν) (indicator (R.tuples e)) i a

theorem coordinateDegree_mem_Icc (R : ReducedGraph k I) (e : Face k I)
    (i : Fin k) (a : Fin (R.size (KGraph.faceTuple e.val e.property i))) :
    R.coordinateDegree e i a ∈ Set.Icc (0 : ℝ) 1 := by
  let : ∀ X : Face (k - 1) I, Nonempty (Fin (R.size X)) :=
    fun X => ⟨⟨0, R.size_pos X⟩⟩
  apply coordinateMean_mem_Icc (fun _ => isProbabilityWeight_uniformWeight)
  intro x
  simp only [indicator]
  split <;> norm_num

theorem CoordinateDense.mono {R : ReducedGraph k I} {d d' : ℝ}
    (h : R.CoordinateDense d) (hdd : d' ≤ d) : R.CoordinateDense d' :=
  fun e i a => hdd.trans (h e i a)

theorem CoordinateDense.le_one {R : ReducedGraph k I} {d : ℝ}
    (h : R.CoordinateDense d) (e : Face k I) (hk : 0 < k) : d ≤ 1 := by
  let i : Fin k := ⟨0, hk⟩
  let a : Fin (R.size (KGraph.faceTuple e.val e.property i)) :=
    ⟨0, R.size_pos _⟩
  exact (h e i a).trans (R.coordinateDegree_mem_Icc e i a).2

theorem mixedCoordinateDegree_zero (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (e : Face k I) (i : Fin k)
    (a : Fin (R.size (KGraph.faceTuple e.val e.property i))) :
    R.mixedCoordinateDegree σ e (fun _ => 0) i a = R.coordinateDegree e i a := rfl

theorem mixedCoordinateDegree_mem_Icc (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (ht : 0 < t) (e : Face k I) (ν : Fin k → ℕ) (i : Fin k)
    (a : Fin (R.size (KGraph.faceTuple e.val e.property i))) :
    R.mixedCoordinateDegree σ e ν i a ∈ Set.Icc (0 : ℝ) 1 := by
  apply coordinateMean_mem_Icc (R.mixedWeights_probability σ ht e ν)
  intro x
  simp only [indicator]
  split <;> norm_num

theorem mixedCoordinateDegree_update_of_le (R : ReducedGraph k I)
    (σ : R.RoundSamples t) (j : ℕ) (S : ∀ X, Fin t → Fin (R.size X))
    (e : Face k I) (ν : Fin k → ℕ) (hν : ∀ i, ν i ≤ j) (i : Fin k)
    (a : Fin (R.size (KGraph.faceTuple e.val e.property i))) :
    R.mixedCoordinateDegree (Function.update σ j S) e ν i a =
      R.mixedCoordinateDegree σ e ν i a := by
  have hweights : R.mixedWeights (Function.update σ j S) e ν =
      R.mixedWeights σ e ν := by
    funext l
    exact R.roundWeight_update_of_le σ j S (hν l) _
  simp only [mixedCoordinateDegree, hweights]

/-- A prescribed coordinate does not depend on its round weight. -/
theorem mixedCoordinateDegree_profile_congr (R : ReducedGraph k I)
    (σ : R.RoundSamples t) (ht : 0 < t) (e : Face k I) (ν ν' : Fin k → ℕ)
    (i : Fin k) (a : Fin (R.size (KGraph.faceTuple e.val e.property i)))
    (hν : ∀ l, l ≠ i → ν l = ν' l) :
    R.mixedCoordinateDegree σ e ν i a = R.mixedCoordinateDegree σ e ν' i a := by
  apply coordinateMean_weights_congr (R.mixedWeights_probability σ ht e ν)
    (R.mixedWeights_probability σ ht e ν') _ i a
  intro l hli
  simp only [mixedWeights, hν l hli]

theorem ofConstituents_coordinateDegree (B : Face k I → Palette k (Fin s))
    (hs : 0 < s) (e : Face k I) (i : Fin k) (a : Fin s) :
    (ofConstituents B hs).coordinateDegree e i a =
      Palette.conditionalDegree (B e) (uniformWeight (Fin s)) i a := by
  let : NeZero s := ⟨hs.ne'⟩
  rw [Palette.conditionalDegree_eq_sample_update _ isProbabilityWeight_uniformWeight]
  simp only [coordinateDegree, coordinateMean, mean, piWeight, indicator, ofConstituents]
  apply Finset.sum_congr rfl
  intro x _
  congr 2

theorem ofConstituents_coordinateDense_iff (B : Face k I → Palette k (Fin s))
    (hs : 0 < s) (d : ℝ) :
    (ofConstituents B hs).CoordinateDense d ↔
      ∀ e, (B e).CoordinateDegreeAtLeast (uniformWeight (Fin s)) d := by
  constructor
  · intro h e i a _
    rw [← ofConstituents_coordinateDegree B hs]
    exact h e i a
  · intro h e i a
    rw [ofConstituents_coordinateDegree B hs e i a]
    apply h e i a
    dsimp only [uniformWeight]
    simp only [Fintype.card_fin]
    exact div_pos (by norm_num) (Nat.cast_pos.mpr hs)

/-- The degree in the sampled palette is the empirical conditional degree
in the original constituent, evaluated at the actual sampled color. -/
theorem sampledConstituents_coordinateDegree (R : ReducedGraph k I)
    (S : ∀ X, Fin s → Fin (R.size X)) (hs : 0 < s)
    (e : Face k I) (i : Fin k) (a : Fin s) :
    Palette.conditionalDegree (R.sampledConstituents S e) (uniformWeight (Fin s)) i a =
      coordinateMean (fun j => Palette.pushWeight (S (KGraph.faceTuple e.val e.property j))
        (uniformWeight (Fin s))) (indicator (R.tuples e)) i
          (S (KGraph.faceTuple e.val e.property i) a) := by
  let : NeZero s := ⟨hs.ne'⟩
  rw [coordinateMean_pushWeight_pi,
    Palette.conditionalDegree_eq_sample_update _ isProbabilityWeight_uniformWeight]
  simp only [coordinateMean, mean, piWeight, indicator, mem_sampledConstituents]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : R.sampleTuple S e (Function.update x i a) ∈ R.tuples e
  · have hx' : (fun j => S (KGraph.faceTuple e.val e.property j)
        (Function.update x i a j)) ∈ R.tuples e := hx
    simp only [hx, hx', ↓reduceIte]
  · have hx' : (fun j => S (KGraph.faceTuple e.val e.property j)
        (Function.update x i a j)) ∉ R.tuples e := hx
    simp only [hx, hx', ↓reduceIte]

end SingletonTransfer.ReducedGraph
