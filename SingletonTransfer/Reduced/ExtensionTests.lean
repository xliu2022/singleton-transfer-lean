module

public import SingletonTransfer.Reduced.MixedRounds

/-!
# Conditional tests indexed by a face and an extension

Simultaneous sampling is indexed by a face `X` and a new index `z`.
Their union determines the constituent, and the coordinate belonging to
`X` is set to round zero before taking its conditional density.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

universe u

open WeightedKernel Reduced.Sampling

variable {k t : ℕ} {I : Type u} [LinearOrder I]

attribute [local instance] Classical.propDecidable

/-- The conditional density test for replacing the class of `X` inside
the constituent `X ∪ {z}`.  Nonextensions carry the constant zero test. -/
def extensionTest (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (hk : 0 < k) (X : Face (k - 1) I) (z : I)
    (ν : Fin k → ℕ) (v : Fin (R.size X)) : ℝ :=
  if hz : z ∉ X.val then
    let e := extensionFace hk X z hz
    let i := extensionPosition hk X z hz
    coordinateMean (R.mixedWeights σ e (Function.update ν i 0))
      (indicator (R.tuples e)) i
      (Fin.cast (congrArg R.size (faceTuple_extensionPosition hk X z hz).symm) v)
  else 0

/-- Every extension test takes its values in `[0,1]`. -/
theorem extensionTest_mem_Icc (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (ht : 0 < t) (hk : 0 < k) (X : Face (k - 1) I) (z : I)
    (ν : Fin k → ℕ) (v : Fin (R.size X)) :
    R.extensionTest σ hk X z ν v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold extensionTest
  split
  · apply coordinateMean_mem_Icc (R.mixedWeights_probability σ ht _ _)
    intro a
    simp only [indicator]
    split <;> norm_num
  · norm_num

private theorem coordinateMean_cast_face (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (e e' : Face k I) (i i' : Fin k) (he : e' = e) (hi : i' = i)
    (hface : KGraph.faceTuple e'.val e'.property i' =
      KGraph.faceTuple e.val e.property i)
    (ν : Fin k → ℕ) (v : Fin (R.size (KGraph.faceTuple e.val e.property i))) :
    coordinateMean (R.mixedWeights σ e' (Function.update ν i' 0))
      (indicator (R.tuples e')) i' (Fin.cast (congrArg R.size hface.symm) v) =
        coordinateMean (R.mixedWeights σ e (Function.update ν i 0))
          (indicator (R.tuples e)) i v := by
  cases he
  cases hi
  rfl

/-- Reconstructing a constituent from one of its faces and the deleted
vertex recovers its original conditional density function. -/
theorem extensionTest_faceTuple (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (hk : 0 < k) (e : Face k I) (i : Fin k) (ν : Fin k → ℕ) :
    R.extensionTest σ hk (KGraph.faceTuple e.val e.property i)
      (e.val.orderEmbOfFin e.property i) ν =
        coordinateMean (R.mixedWeights σ e (Function.update ν i 0))
          (indicator (R.tuples e)) i := by
  funext v
  simp only [extensionTest, dite_eq_left (deletedVertex_not_mem_face e i)]
  exact coordinateMean_cast_face R σ _ _ _ _ (extensionFace_faceTuple hk e i)
    (extensionPosition_faceTuple hk e i)
    (faceTuple_extensionPosition hk _ _ (deletedVertex_not_mem_face e i)) ν v

/-- The average of a face-extension test is the mixed density with that
coordinate still in the original full class. -/
theorem average_extensionTest_faceTuple (R : ReducedGraph k I)
    (σ : R.RoundSamples t) (ht : 0 < t) (hk : 0 < k)
    (e : Face k I) (i : Fin k) (ν : Fin k → ℕ) :
    average (R.extensionTest σ hk (KGraph.faceTuple e.val e.property i)
      (e.val.orderEmbOfFin e.property i) ν) =
        R.mixedDensity σ e (Function.update ν i 0) := by
  rw [extensionTest_faceTuple]
  exact R.average_conditional_zero σ ht e ν i

/-- The sampled average of the test is exactly the density after the
unique new-round coordinate has been replaced by its sampled class. -/
theorem average_extensionTest_sample_eq_mixedDensity (R : ReducedGraph k I)
    (σ : R.RoundSamples t) (ht : 0 < t) (hk : 0 < k)
    (j : ℕ) (S : ∀ X, Fin t → Fin (R.size X))
    (e : Face k I) (ν : Fin k → ℕ) (i : Fin k) (hi : ν i = j + 1)
    (hrest : ∀ l, l ≠ i → ν l ≤ j) :
    average (R.extensionTest σ hk (KGraph.faceTuple e.val e.property i)
      (e.val.orderEmbOfFin e.property i) ν ∘ S (KGraph.faceTuple e.val e.property i)) =
        R.mixedDensity (Function.update σ j S) e ν := by
  rw [extensionTest_faceTuple]
  exact (R.mixedDensity_replace_round σ ht j S e ν i hi hrest).symm

end SingletonTransfer.ReducedGraph
