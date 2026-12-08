module

public import Mathlib.Probability.Kernel.Representation
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Symmetric realization of a pair sampling law

A universal sampler, parametrized by the probability measure itself, makes
identical conditional laws use exactly the same quantile map.  This gives
pointwise symmetry in the two vertices, without ordering the vertex space
or assuming that its probability measure is atomless.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Stationarity

open MeasureTheory ProbabilityTheory Function
open scoped unitInterval

/-- The tautological Markov kernel on the space of probability measures. -/
def probabilityLawKernel (Y : Type*) [MeasurableSpace Y] : Kernel (ProbabilityMeasure Y) Y where
  toFun := fun μ => μ.val
  measurable' := measurable_subtype_coe

instance probabilityLawKernel_markov (Y : Type*) [MeasurableSpace Y] :
    IsMarkovKernel (probabilityLawKernel Y) where
  isProbabilityMeasure μ := μ.property

/-- Every symmetric pair Markov kernel has one jointly measurable realization which is
itself pointwise symmetric.  The equality of laws is an actual push-forward identity. -/
theorem exists_symmetric_pair_realization {Ω : Type*} [MeasurableSpace Ω]
    (κ : Kernel (Ω × Ω) I) [IsMarkovKernel κ]
    (hsym : ∀ x y, κ (x, y) = κ (y, x)) :
    ∃ T : Ω → Ω → I → I,
      Measurable (fun p : (Ω × Ω) × I => T p.1.1 p.1.2 p.2) ∧
      (∀ x y u, T x y u = T y x u) ∧
      (∀ x y, (volume : Measure I).map (T x y) = κ (x, y)) := by
  obtain ⟨f, hf, hmap⟩ := (probabilityLawKernel I).exists_measurable_map_eq_unitInterval
  let law : Ω × Ω → ProbabilityMeasure I := fun p => ⟨κ p, inferInstance⟩
  have hlaw : Measurable law := κ.measurable.subtype_mk
  refine ⟨fun x y u => f (law (x, y)) u, ?_, ?_, ?_⟩
  · exact hf.comp ((hlaw.comp measurable_fst).prodMk measurable_snd)
  · intro x y u
    apply congrArg (fun μ => f μ u)
    exact Subtype.ext (hsym x y)
  · intro x y
    exact hmap (law (x, y))

end SingletonTransfer.Structure.Stationarity
