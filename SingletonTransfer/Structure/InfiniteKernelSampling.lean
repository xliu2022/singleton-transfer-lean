module

public import SingletonTransfer.Structure.FiniteKernelSampling
public import Mathlib.Probability.ProductMeasure

/-!
# Actual sampling of an entire conditionally independent array

The source of randomness is the genuine product of uniform measures, with
one fresh coordinate for every array index.  Its finite restrictions have
the laws used by `FiniteKernelSampling`.  Equality of all finite joint
marginals, including the base variable, therefore gives equality of the
whole joint laws.  No representation theorem or independent-edge
assumption is used: the hypothesis is actual conditional independence.

The argument works for arbitrary index types with their product sigma
algebras, and in particular for the countable face indices needed by the
rank construction.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.InfiniteKernelSampling

open MeasureTheory ProbabilityTheory Set Function
open scoped unitInterval ProbabilityTheory ENNReal

section JointMarginals

variable {ι B : Type*} [MeasurableSpace B]
  {C : ι → Type*} [∀ i, MeasurableSpace (C i)]

/-- Restriction of the array coordinates while retaining the entire base
variable. -/
def jointRestrict (J : Finset ι) (p : B × (∀ i, C i)) : B × (∀ j : J, C j) :=
  (p.1, J.restrict p.2)

theorem measurable_jointRestrict (J : Finset ι) :
    Measurable (jointRestrict (B := B) (C := C) J) :=
  measurable_fst.prodMk ((Finset.measurable_restrict J).comp measurable_snd)

/-- Finite joint marginals determine a finite measure on a base variable
and an arbitrary product of coordinate spaces. -/
theorem measure_eq_of_joint_finite_marginals
    (μ ν : Measure (B × (∀ i, C i))) [IsFiniteMeasure μ]
    (h : ∀ J : Finset ι, μ.map (jointRestrict J) = ν.map (jointRestrict J)) :
    μ = ν := by
  have hmass : μ univ = ν univ := by
    have hm := congrArg (fun η => η univ) (h ∅)
    simpa only [Measure.map_apply (measurable_jointRestrict ∅) MeasurableSet.univ,
      preimage_univ] using hm
  let D := image2 (· ×ˢ ·) {s : Set B | MeasurableSet s} (measurableCylinders C)
  have hspan : IsCountablySpanning (measurableCylinders C) :=
    ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders C, iUnion_const _⟩
  refine ext_of_generate_finite D ?_ ?_ ?_ hmass
  · exact (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet
      generateFrom_measurableCylinders isCountablySpanning_measurableSet hspan).symm
  · exact MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_measurableCylinders
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders t).mp ht
    have hm := congrArg (fun η => η (s ×ˢ S)) (h J)
    rw [Measure.map_apply (measurable_jointRestrict J) (hs.prod hS),
      Measure.map_apply (measurable_jointRestrict J) (hs.prod hS)] at hm
    exact hm

end JointMarginals

section UniformRestriction

variable {ι : Type*}

/-- Every finite block of the actual infinite uniform product has exactly
the ordinary finite product distribution. -/
theorem measurePreserving_uniform_restrict (J : Finset ι) :
    MeasurePreserving (J.restrict (π := fun _ => I))
      (Measure.infinitePi (fun _ : ι => (volume : Measure I)))
      (Measure.pi (fun _ : J => (volume : Measure I))) :=
  ⟨Finset.measurable_restrict J, Measure.infinitePi_map_restrict _⟩

end UniformRestriction

section ConditionalSampling

variable {ι B : Type*} [MeasurableSpace B]
  {C : ι → Type*} [∀ i, MeasurableSpace (C i)]
  [∀ i, StandardBorelSpace (C i)] [∀ i, Nonempty (C i)]

open FiniteKernelSampling

/-- An already realized base model, together with an actual independent
uniform product, realizes the complete joint law of a conditionally
independent array.  The base law equality also ensures finiteness of the
source measure; no countability assumption on the index type is needed. -/
theorem jointSampleAll_condDistrib_map_of_baseModel
    {Ω Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ∀ i, Ω → C i) (Y : Ω → B)
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (hind : ProbabilityTheory.iCondIndepFun (.comap Y inferInstance) hY.comap_le X μ)
    (ρ : Measure Z) [SFinite ρ] (F : Z → B) (hF : Measurable F)
    (hmap : ρ.map F = μ.map Y) :
    (ρ.prod (Measure.infinitePi (fun _ : ι => (volume : Measure I)))).map
      (fun p : Z × (ι → I) =>
        (F p.1, sampleAll (fun i => condDistrib (X i) Y μ) (F p.1, p.2))) =
          μ.map (fun ω => (Y ω, fun i => X i ω)) := by
  have : IsFiniteMeasure (ρ.map F) := by rw [hmap]; infer_instance
  have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_of_map hF.aemeasurable
  have hsample : Measurable (fun p : Z × (ι → I) =>
      (F p.1, sampleAll (fun i => condDistrib (X i) Y μ) (F p.1, p.2))) :=
    (measurable_jointSampleAll (fun i => condDistrib (X i) Y μ)).comp
      ((hF.comp measurable_fst).prodMk measurable_snd)
  have htarget : Measurable (fun ω => (Y ω, fun i => X i ω)) :=
    hY.prodMk (measurable_pi_iff.mpr hX)
  apply measure_eq_of_joint_finite_marginals
  intro J
  rw [Measure.map_map (measurable_jointRestrict J) hsample,
    Measure.map_map (measurable_jointRestrict J) htarget]
  have hr : MeasurePreserving
      (fun p : Z × (ι → I) => (p.1, J.restrict p.2))
      (ρ.prod (Measure.infinitePi (fun _ : ι => (volume : Measure I))))
      (ρ.prod (Measure.pi (fun _ : J => (volume : Measure I)))) :=
    (MeasurePreserving.id ρ).prod (measurePreserving_uniform_restrict J)
  have hs : Measurable (fun p : Z × (J → I) =>
      (F p.1, sampleAll (fun j : J => condDistrib (X j) Y μ) (F p.1, p.2))) :=
    (measurable_jointSampleAll (fun j : J => condDistrib (X j) Y μ)).comp
      ((hF.comp measurable_fst).prodMk measurable_snd)
  have hindJ : ProbabilityTheory.iCondIndepFun (.comap Y inferInstance) hY.comap_le
      (fun j : J => X j) μ :=
    Kernel.iIndepFun.precomp Subtype.val_injective hind
  calc
    _ = (ρ.prod (Measure.pi (fun _ : J => (volume : Measure I)))).map
        (fun p : Z × (J → I) =>
          (F p.1, sampleAll (fun j : J => condDistrib (X j) Y μ) (F p.1, p.2))) := by
      rw [← hr.map_eq, Measure.map_map hs hr.measurable]
      rfl
    _ = μ.map (fun ω => (Y ω, fun j : J => X j ω)) :=
      FiniteKernelSampling.jointSampleAll_condDistrib_map_of_baseModel μ
        (fun j : J => X j) Y (fun j => hX j) hY hindJ ρ F hF hmap
    _ = _ := rfl

/-- The entire original conditional array can be sampled after drawing
its base variable and an independent product of fresh uniform coordinates. -/
theorem jointSampleAll_condDistrib_map
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ∀ i, Ω → C i) (Y : Ω → B)
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (hind : ProbabilityTheory.iCondIndepFun (.comap Y inferInstance) hY.comap_le X μ) :
    ((μ.map Y).prod (Measure.infinitePi (fun _ : ι => (volume : Measure I)))).map
      (fun p => (p.1, sampleAll (fun i => condDistrib (X i) Y μ) p)) =
        μ.map (fun ω => (Y ω, fun i => X i ω)) := by
  simpa only [id_eq, Measure.map_id] using
    (jointSampleAll_condDistrib_map_of_baseModel μ X Y hX hY hind
      (μ.map Y) id measurable_id (Measure.map_id))

/-- The same full-array construction as an actual measure-preserving map. -/
theorem measurePreserving_jointSampleAll_condDistrib_of_baseModel
    {Ω Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ∀ i, Ω → C i) (Y : Ω → B)
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (hind : ProbabilityTheory.iCondIndepFun (.comap Y inferInstance) hY.comap_le X μ)
    (ρ : Measure Z) [SFinite ρ] (F : Z → B) (hF : Measurable F)
    (hmap : ρ.map F = μ.map Y) :
    MeasurePreserving
      (fun p : Z × (ι → I) =>
        (F p.1, sampleAll (fun i => condDistrib (X i) Y μ) (F p.1, p.2)))
      (ρ.prod (Measure.infinitePi (fun _ : ι => (volume : Measure I))))
      (μ.map (fun ω => (Y ω, fun i => X i ω))) :=
  ⟨(measurable_jointSampleAll (fun i => condDistrib (X i) Y μ)).comp
      ((hF.comp measurable_fst).prodMk measurable_snd),
    jointSampleAll_condDistrib_map_of_baseModel μ X Y hX hY hind ρ F hF hmap⟩

end ConditionalSampling

end SingletonTransfer.Structure.InfiniteKernelSampling
