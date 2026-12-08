module

public import SingletonTransfer.Structure.StationarityRealization

/-!
# A universal sampler determined by the input probability measure

The already defined tautological kernel on `ProbabilityMeasure C` is
randomized once. Every Markov kernel then uses this same measurable sampler
after passing to its actual probability-measure-valued map. Equal conditional
measures therefore give pointwise equal outputs for every uniform input.

Only the output space C is assumed to be nonempty and standard Borel. The
parameter space can be any measurable space. All sampling identities below
are exact push-forward identities, rather than hypotheses on a realization.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.UniversalKernelSampler

open MeasureTheory ProbabilityTheory Function
open scoped unitInterval

section KernelLaw

variable {α C : Type*} [MeasurableSpace α] [MeasurableSpace C]

/-- The actual probability-measure-valued function underlying a Markov kernel. -/
def kernelLaw (κ : Kernel α C) [IsMarkovKernel κ] (a : α) : ProbabilityMeasure C :=
  ⟨κ a, inferInstance⟩

@[simp] theorem kernelLaw_coe (κ : Kernel α C) [IsMarkovKernel κ] (a : α) :
    (kernelLaw κ a : Measure C) = κ a := rfl

theorem measurable_kernelLaw (κ : Kernel α C) [IsMarkovKernel κ] :
    Measurable (kernelLaw κ) := κ.measurable.subtype_mk

theorem kernelLaw_eq_iff (κ : Kernel α C) [IsMarkovKernel κ] (a b : α) :
    kernelLaw κ a = kernelLaw κ b ↔ κ a = κ b :=
  ⟨fun h => congrArg (fun ρ : ProbabilityMeasure C => (ρ : Measure C)) h,
    fun h => Subtype.ext h⟩

end KernelLaw

section Universal

variable (C : Type*) [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]

/-- A single jointly measurable sampler for every probability measure on C.
The choice is made once for C, before any parameterized kernel is supplied. -/
def sampler : ProbabilityMeasure C → I → C :=
  Classical.choose (Stationarity.probabilityLawKernel C).exists_measurable_map_eq_unitInterval

theorem measurable_sampler : Measurable (uncurry (sampler C)) :=
  (Classical.choose_spec
    (Stationarity.probabilityLawKernel C).exists_measurable_map_eq_unitInterval).1

/-- Each input probability measure is exactly the law of the corresponding sample. -/
theorem sampler_map (ρ : ProbabilityMeasure C) :
    (volume : Measure I).map (sampler C ρ) = (ρ : Measure C) :=
  (Classical.choose_spec
    (Stationarity.probabilityLawKernel C).exists_measurable_map_eq_unitInterval).2 ρ

theorem measurable_sampler_section (ρ : ProbabilityMeasure C) :
    Measurable (sampler C ρ) := (measurable_sampler C).of_uncurry_left

end Universal

section Parameterized

variable {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace C]
  [StandardBorelSpace C] [Nonempty C]

/-- Parameterized sampling through the universal probability-measure sampler. -/
def sampleKernel (κ : Kernel α C) [IsMarkovKernel κ] (a : α) (u : I) : C :=
  sampler C (kernelLaw κ a) u

theorem measurable_sampleKernel (κ : Kernel α C) [IsMarkovKernel κ] :
    Measurable (uncurry (sampleKernel κ)) :=
  (measurable_sampler C).comp
    (((measurable_kernelLaw κ).comp measurable_fst).prodMk measurable_snd)

theorem measurable_sampleKernel_section (κ : Kernel α C) [IsMarkovKernel κ] (a : α) :
    Measurable (sampleKernel κ a) := (measurable_sampleKernel κ).of_uncurry_left

/-- Every parameter has exactly the original kernel law. -/
theorem sampleKernel_map (κ : Kernel α C) [IsMarkovKernel κ] (a : α) :
    (volume : Measure I).map (sampleKernel κ a) = κ a :=
  sampler_map C (kernelLaw κ a)

/-- Even different kernels use pointwise identical samples when their actual
input measures agree. The assertion is for every uniform input, not just a.e. -/
theorem sampleKernel_eq_of_measure_eq (κ : Kernel α C) (η : Kernel β C)
    [IsMarkovKernel κ] [IsMarkovKernel η] (a : α) (b : β)
    (h : κ a = η b) (u : I) : sampleKernel κ a u = sampleKernel η b u := by
  apply congrArg (fun ρ => sampler C ρ u)
  exact Subtype.ext h

/-- A pointwise invariance of the kernel is preserved by the actual sampler. -/
theorem sampleKernel_invariant (κ : Kernel α C) [IsMarkovKernel κ]
    (g : α → α) (h : ∀ a, κ (g a) = κ a) (a : α) (u : I) :
    sampleKernel κ (g a) u = sampleKernel κ a u :=
  sampleKernel_eq_of_measure_eq κ κ (g a) a (h a) u

/-- The relation version avoids choosing or enumerating symmetry generators. -/
theorem sampleKernel_respects_relation (κ : Kernel α C) [IsMarkovKernel κ]
    (r : α → α → Prop) (h : ∀ a b, r a b → κ a = κ b)
    (a b : α) (hab : r a b) (u : I) : sampleKernel κ a u = sampleKernel κ b u :=
  sampleKernel_eq_of_measure_eq κ κ a b (h a b hab) u

/-- A ready-to-use realization theorem with measure-determined pointwise outputs. -/
theorem exists_measure_determined_realization (κ : Kernel α C) [IsMarkovKernel κ] :
    ∃ T : α → I → C,
      Measurable (uncurry T) ∧
      (∀ a, (volume : Measure I).map (T a) = κ a) ∧
      (∀ a b, κ a = κ b → ∀ u, T a u = T b u) :=
  ⟨sampleKernel κ, measurable_sampleKernel κ, sampleKernel_map κ,
    fun a b h u => sampleKernel_eq_of_measure_eq κ κ a b h u⟩

end Parameterized

end SingletonTransfer.Structure.UniversalKernelSampler
