module

public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic

/-!
# Actual finite products of conditional distributions

The finite product kernel below is pointwise the genuine `Measure.pi` of
its component kernels.  Conditional independence then identifies the actual
conditional distribution of a coordinate tuple with the product of the
individual `condDistrib` kernels.  The proof first compares measurable
rectangles, extends by a pi-lambda argument, and uses kernel uniqueness.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory MeasureTheory

section ProductKernel

variable {ι B : Type*} [Fintype ι] [MeasurableSpace B]
  {C : ι → Type*} [∀ i, MeasurableSpace (C i)]

/-- Measurability of the genuine product of a finite family of Markov
kernels, obtained from measurability on product rectangles. -/
theorem measurable_finiteProductKernel
    (κ : ∀ i, Kernel B (C i)) [∀ i, IsMarkovKernel (κ i)] :
    Measurable (fun b => Measure.pi (fun i => κ i b)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_pi (α := C)).symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  simpa only [Measure.pi_pi] using Finset.measurable_fun_prod Finset.univ
    (fun i _ => Kernel.measurable_coe (κ i) (hs i (mem_univ i)))

/-- A finite dependent product of actual Markov kernels. -/
def finiteProductKernel (κ : ∀ i, Kernel B (C i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel B (∀ i, C i) where
  toFun b := Measure.pi (fun i => κ i b)
  measurable' := measurable_finiteProductKernel κ

@[simp]
theorem finiteProductKernel_apply (κ : ∀ i, Kernel B (C i))
    [∀ i, IsMarkovKernel (κ i)] (b : B) :
    finiteProductKernel κ b = Measure.pi (fun i => κ i b) := rfl

instance finiteProductKernel_isMarkov (κ : ∀ i, Kernel B (C i))
    [∀ i, IsMarkovKernel (κ i)] : IsMarkovKernel (finiteProductKernel κ) := by
  constructor
  intro b
  change IsProbabilityMeasure (Measure.pi (fun i => κ i b))
  infer_instance

/-- Product rectangles have precisely the product of the component masses. -/
theorem finiteProductKernel_apply_pi (κ : ∀ i, Kernel B (C i))
    [∀ i, IsMarkovKernel (κ i)] (b : B) (s : ∀ i, Set (C i)) :
    finiteProductKernel κ b (Set.univ.pi s) = ∏ i, κ i b (s i) :=
  Measure.pi_pi _ _

/-- Product-test integration against the actual finite product kernel. -/
theorem integral_finiteProductKernel_prod (κ : ∀ i, Kernel B (C i))
    [∀ i, IsMarkovKernel (κ i)] (b : B) (f : ∀ i, C i → ℝ) :
    ∫ x, ∏ i, f i (x i) ∂finiteProductKernel κ b =
      ∏ i, ∫ x, f i x ∂κ i b :=
  integral_fintype_prod_eq_prod f

/-- Rectangle-wise almost-everywhere equality of finite product-valued
Markov kernels implies almost-everywhere equality of the actual measures. -/
theorem kernel_ae_eq_of_pi
    [MeasurableSpace.CountablyGenerated (∀ i, C i)]
    {ν : Measure B} [IsFiniteMeasure ν]
    (κ η : Kernel B (∀ i, C i)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hpi : ∀ s : ∀ i, Set (C i), (∀ i, MeasurableSet (s i)) →
      (fun b => κ b (Set.univ.pi s)) =ᵐ[ν] fun b => η b (Set.univ.pi s)) :
    κ =ᵐ[ν] η := by
  have hall : ∀ s, MeasurableSet s →
      (fun b => κ b s) =ᵐ[ν] fun b => η b s := by
    intro s hs
    refine MeasurableSpace.induction_on_inter
      (C := fun t _ => (fun b => κ b t) =ᵐ[ν] fun b => η b t)
      (generateFrom_pi (α := C)).symm isPiSystem_pi ?_ ?_ ?_ ?_ s hs
    · simp
    · rintro _ ⟨t, ht, rfl⟩
      exact hpi t (fun i => ht i (mem_univ i))
    · intro t ht ih
      filter_upwards [ih] with b hb
      simp only [measure_compl ht (measure_ne_top _ _), measure_univ, hb]
    · intro t hdisj hmeas ih
      filter_upwards [ae_all_iff.mpr ih] with b hb
      simp only [measure_iUnion hdisj hmeas, hb]
  apply Kernel.ae_eq_of_compProd_eq
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht]
  exact lintegral_congr_ae (ae_restrict_of_ae (hall t ht))

end ProductKernel

section ConditionalLaw

variable {Ω ι B : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [Fintype ι] [mB : MeasurableSpace B]
  {C : ι → Type*} [mC : ∀ i, MeasurableSpace (C i)]
  [∀ i, StandardBorelSpace (C i)] [∀ i, Nonempty (C i)]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Conditional independence of a finite family identifies the genuine
tuple conditional distribution with the finite product of its genuine
one-coordinate conditional distributions. -/
theorem condDistrib_pi_eq_finiteProductKernel
    (X : ∀ i, Ω → C i) (Y : Ω → B)
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (hind : ProbabilityTheory.iCondIndepFun (mB.comap Y) hY.comap_le X μ) :
    condDistrib (fun ω i => X i ω) Y μ =ᵐ[μ.map Y]
      finiteProductKernel (fun i => condDistrib (X i) Y μ) := by
  classical
  have htuple : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hX
  apply kernel_ae_eq_of_pi
  intro s hs
  have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  apply (ae_map_iff hY.aemeasurable
    (measurableSet_eq_fun (Kernel.measurable_coe _ hpi)
      (Kernel.measurable_coe _ hpi))).mpr
  have htupleCE := condDistrib_ae_eq_condExp (μ := μ) hY htuple hpi
  have hcoordCE : ∀ᵐ ω ∂μ, ∀ i,
      (condDistrib (X i) Y μ (Y ω)).real (s i) =
        (μ⟦X i ⁻¹' s i | mB.comap Y⟧) ω :=
    ae_all_iff.mpr (fun i => condDistrib_ae_eq_condExp hY (hX i) (hs i))
  have hevent : (fun ω i => X i ω) ⁻¹' Set.univ.pi s =
      ⋂ i ∈ (Finset.univ : Finset ι), X i ⁻¹' s i := by
    ext ω
    simp
  have hfactor : μ⟦(fun ω i => X i ω) ⁻¹' Set.univ.pi s | mB.comap Y⟧ =ᵐ[μ]
      ∏ i, μ⟦X i ⁻¹' s i | mB.comap Y⟧ := by
    rw [hevent]
    exact (ProbabilityTheory.iCondIndepFun_iff_condExp_inter_preimage_eq_mul
      mC X hX).mp hind Finset.univ (fun i _ => hs i)
  filter_upwards [htupleCE, hcoordCE, hfactor] with ω htupleω hcoordω hfactorω
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [finiteProductKernel_apply_pi, ENNReal.toReal_prod]
  change (condDistrib (fun ω i => X i ω) Y μ (Y ω)).real (Set.univ.pi s) = _
  rw [htupleω, hfactorω, Finset.prod_apply]
  exact Finset.prod_congr rfl (fun i _ => (hcoordω i).symm)

/-- The joint law is the base law composed with the actual finite product
of the coordinate conditional distributions. -/
theorem jointLaw_eq_compProd_finiteProductKernel
    (X : ∀ i, Ω → C i) (Y : Ω → B)
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (hind : ProbabilityTheory.iCondIndepFun (mB.comap Y) hY.comap_le X μ) :
    μ.map (fun ω => (Y ω, fun i => X i ω)) =
      μ.map Y ⊗ₘ finiteProductKernel (fun i => condDistrib (X i) Y μ) := by
  exact (condDistrib_ae_eq_iff_measure_eq_compProd hY.aemeasurable
    (measurable_pi_iff.mpr hX).aemeasurable _).mp
    (condDistrib_pi_eq_finiteProductKernel X Y hX hY hind)

/-- Finite product tests factor under the genuine conditional distribution,
with the equality holding for almost every value of the conditioning variable. -/
theorem integral_condDistrib_pi_prod
    (X : ∀ i, Ω → C i) (Y : Ω → B)
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (hind : ProbabilityTheory.iCondIndepFun (mB.comap Y) hY.comap_le X μ)
    (f : ∀ i, C i → ℝ) :
    (fun b => ∫ x, ∏ i, f i (x i) ∂condDistrib (fun ω i => X i ω) Y μ b) =ᵐ[μ.map Y]
      fun b => ∏ i, ∫ x, f i x ∂condDistrib (X i) Y μ b := by
  filter_upwards [condDistrib_pi_eq_finiteProductKernel X Y hX hY hind] with b hb
  rw [hb]
  exact integral_finiteProductKernel_prod _ b f

end ConditionalLaw

end SingletonTransfer.Structure
