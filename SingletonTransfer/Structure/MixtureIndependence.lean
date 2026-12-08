module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-!
# Independent copies remove a shared mixture parameter

Two samples use the same parameter and independent sampling coordinates.
If their actual unconditional outputs are independent, then almost every
parameter gives exactly the unconditional output law.  The proof applies
zero variance to the conditional mean of each bounded real test, then uses
uniqueness of actual finite kernels to obtain equality of whole measures.

Only countable generation of the output measurable space is needed; the
parameter and sampling spaces are arbitrary probability spaces.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.MixtureIndependence

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal ProbabilityTheory MeasureTheory

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

section RealTests

variable (ν : Measure A) (ρ : Measure B) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

/-- Independence of two copies sharing their first coordinate forces the
mean over the second coordinate to be almost surely constant. -/
theorem sectionIntegral_ae_eq_integral_of_indep
    (f : A × B → ℝ) (hf : Measurable f) (hbound : ∀ p, ‖f p‖ ≤ 1)
    (hind : IndepFun (fun p : A × (B × B) => f (p.1, p.2.1))
      (fun p : A × (B × B) => f (p.1, p.2.2)) (ν.prod (ρ.prod ρ))) :
    (fun a => ∫ b, f (a, b) ∂ρ) =ᵐ[ν] fun _ => ∫ p, f p ∂ν.prod ρ := by
  let q : A → ℝ := fun a => ∫ b, f (a, b) ∂ρ
  have hqmeas : StronglyMeasurable q := hf.stronglyMeasurable.integral_prod_right'
  have hqbound : ∀ a, ‖q a‖ ≤ 1 := by
    intro a
    simpa [q, measureReal_def] using
      norm_integral_le_of_norm_le_const (μ := ρ) (Eventually.of_forall fun b => hbound (a, b))
  have hqlp : MemLp q 2 ν :=
    MemLp.of_bound hqmeas.aestronglyMeasurable 1 (Eventually.of_forall hqbound)
  have hfi : Integrable f (ν.prod ρ) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hbound)
  have hqint : (∫ a, q a ∂ν) = ∫ p, f p ∂ν.prod ρ :=
    (integral_prod f hfi).symm
  have hleftmeas : Measurable (fun p : A × (B × B) => f (p.1, p.2.1)) :=
    hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hrightmeas : Measurable (fun p : A × (B × B) => f (p.1, p.2.2)) :=
    hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hleftMap : MeasurePreserving (fun p : A × (B × B) => (p.1, p.2.1))
      (ν.prod (ρ.prod ρ)) (ν.prod ρ) :=
    (MeasurePreserving.id ν).prod measurePreserving_fst
  have hrightMap : MeasurePreserving (fun p : A × (B × B) => (p.1, p.2.2))
      (ν.prod (ρ.prod ρ)) (ν.prod ρ) :=
    (MeasurePreserving.id ν).prod measurePreserving_snd
  have hleft : (∫ p : A × (B × B), f (p.1, p.2.1) ∂ν.prod (ρ.prod ρ)) =
      ∫ p, f p ∂ν.prod ρ := by
    rw [← integral_map hleftMap.measurable.aemeasurable hf.aestronglyMeasurable,
      hleftMap.map_eq]
  have hright : (∫ p : A × (B × B), f (p.1, p.2.2) ∂ν.prod (ρ.prod ρ)) =
      ∫ p, f p ∂ν.prod ρ := by
    rw [← integral_map hrightMap.measurable.aemeasurable hf.aestronglyMeasurable,
      hrightMap.map_eq]
  have hfactor := hind.integral_fun_mul_eq_mul_integral
    hleftmeas.aestronglyMeasurable hrightmeas.aestronglyMeasurable
  rw [hleft, hright] at hfactor
  have hmul : Integrable
      (fun p : A × (B × B) => f (p.1, p.2.1) * f (p.1, p.2.2))
      (ν.prod (ρ.prod ρ)) := by
    apply Integrable.of_bound (hleftmeas.mul hrightmeas).aestronglyMeasurable 1
    apply Eventually.of_forall
    intro p
    change ‖f (p.1, p.2.1) * f (p.1, p.2.2)‖ ≤ 1
    rw [norm_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul (hbound (p.1, p.2.1)) (hbound (p.1, p.2.2))
        (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hsecond : (∫ a, q a ^ 2 ∂ν) =
      ∫ p : A × (B × B), f (p.1, p.2.1) * f (p.1, p.2.2) ∂ν.prod (ρ.prod ρ) := by
    rw [integral_prod _ hmul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro a
    change (∫ b, f (a, b) ∂ρ) ^ 2 =
      ∫ p : B × B, f (a, p.1) * f (a, p.2) ∂ρ.prod ρ
    simpa only [pow_two] using
      (integral_prod_mul (μ := ρ) (ν := ρ) (fun b => f (a, b)) (fun b => f (a, b))).symm
  have hvariance : variance q ν = 0 := by
    rw [variance_eq_sub hqlp]
    change (∫ a, q a ^ 2 ∂ν) - (∫ a, q a ∂ν) ^ 2 = 0
    rw [hsecond, hfactor, hqint, pow_two, sub_self]
  filter_upwards [ae_eq_integral_of_variance_eq_zero hqlp hvariance] with a ha
  exact ha.trans hqint

end RealTests

section Kernel

variable (ρ : Measure B) [IsProbabilityMeasure ρ] (F : A × B → C)

/-- The genuine probability law of the output at each parameter. -/
def sectionKernel : Kernel A C :=
  (Kernel.id.prod (Kernel.const A ρ)).map F

theorem sectionKernel_apply (hF : Measurable F) (a : A) :
    sectionKernel ρ F a = ρ.map (fun b => F (a, b)) := by
  apply Measure.ext
  intro s hs
  have hFa : Measurable (fun b : B => F (a, b)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [sectionKernel, Kernel.map_apply' _ hF a hs,
    Kernel.id_prod_apply' _ a (hs.preimage hF), Kernel.const_apply,
    Measure.map_apply hFa hs]
  rfl

theorem sectionKernel_isMarkov (hF : Measurable F) : IsMarkovKernel (sectionKernel ρ F) :=
  Kernel.IsMarkovKernel.map _ hF

end Kernel

section WholeLaw

variable (ν : Measure A) (ρ : Measure B) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  (F : A × B → C) (hF : Measurable F)
  (hind : IndepFun (fun p : A × (B × B) => F (p.1, p.2.1))
    (fun p : A × (B × B) => F (p.1, p.2.2)) (ν.prod (ρ.prod ρ)))

include hF hind

/-- Each measurable event has almost surely the unconditional probability,
derived from actual independence of the two shared-parameter copies. -/
theorem sectionLaw_event_ae_eq (s : Set C) (hs : MeasurableSet s) :
    (fun a => (ρ.map (fun b => F (a, b))) s) =ᵐ[ν]
      fun _ => ((ν.prod ρ).map F) s := by
  let φ : C → ℝ := s.indicator (fun _ => 1)
  have hφ : Measurable φ := measurable_const.indicator hs
  have hφbound : ∀ c, ‖φ c‖ ≤ 1 := by
    intro c
    by_cases hc : c ∈ s <;> simp [φ, hc]
  have hmean := sectionIntegral_ae_eq_integral_of_indep ν ρ (φ ∘ F)
    (hφ.comp hF) (fun p => hφbound (F p)) (hind.comp hφ hφ)
  have hglobal : (∫ p, φ (F p) ∂ν.prod ρ) = ((ν.prod ρ).map F).real s := by
    rw [← integral_map hF.aemeasurable hφ.aestronglyMeasurable]
    exact integral_indicator_one hs
  filter_upwards [hmean] with a ha
  have hsection : (∫ b, φ (F (a, b)) ∂ρ) = (ρ.map (fun b => F (a, b))).real s := by
    have hFa : Measurable (fun b : B => F (a, b)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [← integral_map hFa.aemeasurable hφ.aestronglyMeasurable]
    exact integral_indicator_one hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact hsection.symm.trans (ha.trans hglobal)

/-- Actual independence of two copies sharing the mixture parameter
forces almost every section law to equal the full output law as a measure. -/
theorem sectionLaw_ae_eq_of_indep [MeasurableSpace.CountablyGenerated C] :
    (fun a => ρ.map (fun b => F (a, b))) =ᵐ[ν] fun _ => (ν.prod ρ).map F := by
  let κ := sectionKernel ρ F
  let η := Kernel.const A ((ν.prod ρ).map F)
  have : IsMarkovKernel κ := sectionKernel_isMarkov ρ F hF
  have hkernel : κ =ᵐ[ν] η := by
    apply Kernel.ae_eq_of_compProd_eq
    apply Measure.ext_prod
    intro s t hs ht
    rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht]
    apply lintegral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [sectionLaw_event_ae_eq ν ρ F hF hind t ht] with a ha
    change sectionKernel ρ F a t = ((ν.prod ρ).map F) t
    rw [sectionKernel_apply ρ F hF a]
    exact ha
  filter_upwards [hkernel] with a ha
  change sectionKernel ρ F a = (ν.prod ρ).map F at ha
  rw [sectionKernel_apply ρ F hF a] at ha
  exact ha

/-- A single fixed value of the shared parameter realizes the complete
original output law.  The existence follows from its probability-one set. -/
theorem exists_sectionLaw_eq_of_indep [MeasurableSpace.CountablyGenerated C] :
    ∃ a, ρ.map (fun b => F (a, b)) = (ν.prod ρ).map F :=
  (sectionLaw_ae_eq_of_indep ν ρ F hF hind).exists

end WholeLaw

end SingletonTransfer.Structure.MixtureIndependence
