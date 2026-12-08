module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Localization of the actual conditional probability kernel

If all event conditional expectations given an observation agree with those
given a measurable function of that observation, the genuine regular
conditional distribution is the pullback of the smaller one. Equality is
an equality of probability measures almost everywhere, not a separate
almost-everywhere statement for each event.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Ω B D C : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
  [MeasurableSpace D] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Eventwise conditional equality determines the actual conditional kernel. -/
theorem condDistrib_ae_eq_comap_of_condExp
    (X : Ω → C) (Y : Ω → B) (Z : Ω → D)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (g : B → D) (hg : Measurable g) (hZY : Z = g ∘ Y)
    (hlocal : ∀ s : Set C, MeasurableSet s →
      μ⟦X ⁻¹' s | MeasurableSpace.comap Y inferInstance⟧ =ᵐ[μ]
        μ⟦X ⁻¹' s | MeasurableSpace.comap Z inferInstance⟧) :
    condDistrib X Y μ =ᵐ[μ.map Y] (condDistrib X Z μ).comap g hg := by
  apply Kernel.ae_eq_of_compProd_eq
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht]
  apply lintegral_congr_ae
  apply ae_restrict_of_ae
  apply (ae_map_iff hY.aemeasurable
    (measurableSet_eq_fun (Kernel.measurable_coe (condDistrib X Y μ) ht)
      (Kernel.measurable_coe ((condDistrib X Z μ).comap g hg) ht))).mpr
  have hreal := (condDistrib_ae_eq_condExp hY hX ht).trans
    ((hlocal t ht).trans (condDistrib_ae_eq_condExp hZ hX ht).symm)
  filter_upwards [hreal] with ω hω
  change condDistrib X Y μ (Y ω) t = condDistrib X Z μ ((g ∘ Y) ω) t
  rw [← hZY]
  exact (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top (condDistrib X Y μ (Y ω)) t)
    (measure_ne_top (condDistrib X Z μ (Z ω)) t)).mp hω

end SingletonTransfer.Structure
