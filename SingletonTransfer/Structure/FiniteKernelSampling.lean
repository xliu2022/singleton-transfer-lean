module

public import SingletonTransfer.Structure.ConditionalProductLaw
public import SingletonTransfer.Structure.UniversalKernelSampler

/-!
# Sampling actual finite product kernels with independent uniforms

Each coordinate is sampled using the frozen universal kernel sampler and
its own coordinate of the genuine product of uniform measures on `[0,1]`.
The resulting push-forward is exactly the finite product kernel, both for
each fixed parameter and jointly with an arbitrary sigma-finite base law.
An already constructed model of the base variable can be substituted by
composition of actual measure-preserving maps.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.FiniteKernelSampling

open MeasureTheory ProbabilityTheory Set Function
open scoped unitInterval ProbabilityTheory ENNReal

section JointLaw

variable {B U C : Type*} [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace C]

/-- A jointly measurable sampler with the correct law in every section
pushes the actual product measure to the composition-product law. -/
theorem map_prod_joint_eq_compProd_of_sections
    (κ : Kernel B C) [IsSFiniteKernel κ]
    (ν : Measure B) [SFinite ν] (ξ : Measure U) [SFinite ξ]
    (T : B × U → C) (hT : Measurable T)
    (hsection : ∀ b, ξ.map (fun u => T (b, u)) = κ b) :
    (ν.prod ξ).map (fun p => (p.1, T p)) = ν ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (measurable_fst.prodMk hT) hs,
    Measure.prod_apply (hs.preimage (measurable_fst.prodMk hT)),
    Measure.compProd_apply hs]
  apply lintegral_congr
  intro b
  have hTb : Measurable (fun u : U => T (b, u)) :=
    hT.comp (measurable_const.prodMk measurable_id)
  have hsb : MeasurableSet (Prod.mk b ⁻¹' s) := hs.preimage measurable_prodMk_left
  rw [← hsection b,
    Measure.map_apply hTb hsb]
  rfl

end JointLaw

section Sampler

variable {ι B : Type*} [MeasurableSpace B]
  {C : ι → Type*} [∀ i, MeasurableSpace (C i)]
  [∀ i, StandardBorelSpace (C i)] [∀ i, Nonempty (C i)]

/-- Coordinatewise sampling, using one genuine uniform coordinate per
coordinate kernel. -/
def sampleAll (κ : ∀ i, Kernel B (C i)) [∀ i, IsMarkovKernel (κ i)]
    (p : B × (ι → I)) : ∀ i, C i :=
  fun i => UniversalKernelSampler.sampleKernel (κ i) p.1 (p.2 i)

theorem measurable_sampleAll (κ : ∀ i, Kernel B (C i))
    [∀ i, IsMarkovKernel (κ i)] : Measurable (sampleAll κ) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (UniversalKernelSampler.measurable_sampleKernel (κ i)).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem measurable_sampleAll_section (κ : ∀ i, Kernel B (C i))
    [∀ i, IsMarkovKernel (κ i)] (b : B) :
    Measurable (fun u => sampleAll κ (b, u)) :=
  (measurable_sampleAll κ).comp measurable_prodMk_left

theorem measurable_jointSampleAll (κ : ∀ i, Kernel B (C i))
    [∀ i, IsMarkovKernel (κ i)] :
    Measurable (fun p : B × (ι → I) => (p.1, sampleAll κ p)) :=
  measurable_fst.prodMk (measurable_sampleAll κ)

variable [Fintype ι]

/-- Every parameter section sends the actual finite product of uniforms to
the actual product of the prescribed kernel measures. -/
theorem measurePreserving_sampleAll_section (κ : ∀ i, Kernel B (C i))
    [∀ i, IsMarkovKernel (κ i)] (b : B) :
    MeasurePreserving (fun u => sampleAll κ (b, u))
      (Measure.pi (fun _ : ι => (volume : Measure I))) (finiteProductKernel κ b) := by
  exact measurePreserving_pi (fun _ : ι => (volume : Measure I)) (fun i => κ i b)
    (fun i => ⟨UniversalKernelSampler.measurable_sampleKernel_section (κ i) b,
      UniversalKernelSampler.sampleKernel_map (κ i) b⟩)

/-- Exact push-forward formula for the independent uniform coordinates. -/
theorem sampleAll_section_map (κ : ∀ i, Kernel B (C i))
    [∀ i, IsMarkovKernel (κ i)] (b : B) :
    (Measure.pi (fun _ : ι => (volume : Measure I))).map (fun u => sampleAll κ (b, u)) =
      finiteProductKernel κ b :=
  (measurePreserving_sampleAll_section κ b).map_eq

/-- The parameter and sampled tuple have exactly the composition-product
law, using a genuine product measure for the source. -/
theorem jointSampleAll_map (κ : ∀ i, Kernel B (C i))
    [∀ i, IsMarkovKernel (κ i)] (ν : Measure B) [SFinite ν] :
    (ν.prod (Measure.pi (fun _ : ι => (volume : Measure I)))).map
      (fun p => (p.1, sampleAll κ p)) = ν ⊗ₘ finiteProductKernel κ :=
  map_prod_joint_eq_compProd_of_sections (finiteProductKernel κ) ν
    (Measure.pi (fun _ : ι => (volume : Measure I))) (sampleAll κ)
    (measurable_sampleAll κ) (sampleAll_section_map κ)

/-- The same joint-law identity packaged as an actual measure-preserving map. -/
theorem measurePreserving_jointSampleAll (κ : ∀ i, Kernel B (C i))
    [∀ i, IsMarkovKernel (κ i)] (ν : Measure B) [SFinite ν] :
    MeasurePreserving (fun p => (p.1, sampleAll κ p))
      (ν.prod (Measure.pi (fun _ : ι => (volume : Measure I))))
      (ν ⊗ₘ finiteProductKernel κ) :=
  ⟨measurable_jointSampleAll κ, jointSampleAll_map κ ν⟩

/-- Substitution of a previously realized base variable preserves the
entire joint law after adding fresh, independent uniform coordinates. -/
theorem measurePreserving_jointSampleAll_of_baseModel
    {Z : Type*} [MeasurableSpace Z]
    (κ : ∀ i, Kernel B (C i)) [∀ i, IsMarkovKernel (κ i)]
    (ρ : Measure Z) [SFinite ρ] (ν : Measure B) [SFinite ν]
    (F : Z → B) (hF : MeasurePreserving F ρ ν) :
    MeasurePreserving (fun p : Z × (ι → I) => (F p.1, sampleAll κ (F p.1, p.2)))
      (ρ.prod (Measure.pi (fun _ : ι => (volume : Measure I))))
      (ν ⊗ₘ finiteProductKernel κ) :=
  (measurePreserving_jointSampleAll κ ν).comp
    (hF.prod (MeasurePreserving.id (Measure.pi (fun _ : ι => (volume : Measure I)))))

/-- An exact push-forward law for any measurable lower-stage model with the
specified base distribution. -/
theorem jointSampleAll_map_of_baseModel
    {Z : Type*} [MeasurableSpace Z]
    (κ : ∀ i, Kernel B (C i)) [∀ i, IsMarkovKernel (κ i)]
    (ρ : Measure Z) [SFinite ρ] (ν : Measure B) [SFinite ν]
    (F : Z → B) (hF : Measurable F) (hmap : ρ.map F = ν) :
    (ρ.prod (Measure.pi (fun _ : ι => (volume : Measure I)))).map
      (fun p : Z × (ι → I) => (F p.1, sampleAll κ (F p.1, p.2))) =
        ν ⊗ₘ finiteProductKernel κ :=
  (measurePreserving_jointSampleAll_of_baseModel κ ρ ν F ⟨hF, hmap⟩).map_eq

/-- Sampling the actual one-coordinate conditional distributions with fresh
uniforms recovers the original joint law of a conditionally independent tuple. -/
theorem jointSampleAll_condDistrib_map
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ∀ i, Ω → C i) (Y : Ω → B)
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (hind : ProbabilityTheory.iCondIndepFun (.comap Y inferInstance) hY.comap_le X μ) :
    ((μ.map Y).prod (Measure.pi (fun _ : ι => (volume : Measure I)))).map
      (fun p => (p.1, sampleAll (fun i => condDistrib (X i) Y μ) p)) =
        μ.map (fun ω => (Y ω, fun i => X i ω)) :=
  (jointSampleAll_map (fun i => condDistrib (X i) Y μ) (μ.map Y)).trans
    (jointLaw_eq_compProd_finiteProductKernel X Y hX hY hind).symm

/-- The original joint law is recovered after substituting any already
realized lower-stage model and adjoining an actual independent coin product. -/
theorem jointSampleAll_condDistrib_map_of_baseModel
    {Ω Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ∀ i, Ω → C i) (Y : Ω → B)
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (hind : ProbabilityTheory.iCondIndepFun (.comap Y inferInstance) hY.comap_le X μ)
    (ρ : Measure Z) [SFinite ρ] (F : Z → B) (hF : Measurable F)
    (hmap : ρ.map F = μ.map Y) :
    (ρ.prod (Measure.pi (fun _ : ι => (volume : Measure I)))).map
      (fun p : Z × (ι → I) =>
        (F p.1, sampleAll (fun i => condDistrib (X i) Y μ) (F p.1, p.2))) =
          μ.map (fun ω => (Y ω, fun i => X i ω)) :=
  (jointSampleAll_map_of_baseModel (fun i => condDistrib (X i) Y μ)
    ρ (μ.map Y) F hF hmap).trans
    (jointLaw_eq_compProd_finiteProductKernel X Y hX hY hind).symm

end Sampler

end SingletonTransfer.Structure.FiniteKernelSampling
