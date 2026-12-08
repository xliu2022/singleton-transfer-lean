module

public import SingletonTransfer.Structure.ConditionalDistributionLocalization
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Symmetry of actual conditional distributions

An invertible measurable relabeling of the conditioning variable only
reindexes the genuine conditional probability kernel. Consequently, a
measure-preserving source transformation which fixes the observed output
and relabels the conditioning variable forces the corresponding conditional
kernel to be invariant almost everywhere.

The symmetry assumption is on the actual random variables and source law,
not on the conditional kernel. Only the output space must be nonempty and
standard Borel; the conditioning space is an arbitrary measurable space.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open MeasureTheory ProbabilityTheory Function
open scoped ProbabilityTheory

variable {Ω B D C : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
  [MeasurableSpace D] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Reindexing a conditioning variable by a measurable equivalence pulls back
the genuine conditional kernel. No source symmetry is needed for this identity. -/
theorem condDistrib_comap_measurableEquiv
    (X : Ω → C) (Y : Ω → B) (hX : Measurable X) (hY : Measurable Y)
    (S : B ≃ᵐ D) :
    (condDistrib X (S ∘ Y) μ).comap S S.measurable =ᵐ[μ.map Y]
      condDistrib X Y μ := by
  have hσ : MeasurableSpace.comap (S ∘ Y) (inferInstance : MeasurableSpace D) =
      MeasurableSpace.comap Y (inferInstance : MeasurableSpace B) := by
    rw [← MeasurableSpace.comap_comp, S.measurableEmbedding.comap_eq]
  symm
  apply condDistrib_ae_eq_comap_of_condExp X Y (S ∘ Y) hX hY
    (S.measurable.comp hY) S S.measurable rfl
  intro s hs
  rw [hσ]

/-- The evaluation form of the whole-measure conditioning-reindexing identity. -/
theorem condDistrib_conditioning_reindex
    (X : Ω → C) (Y : Ω → B) (hX : Measurable X) (hY : Measurable Y)
    (S : B ≃ᵐ D) :
    (fun b => condDistrib X (S ∘ Y) μ (S b)) =ᵐ[μ.map Y]
      condDistrib X Y μ :=
  condDistrib_comap_measurableEquiv X Y hX hY S

omit [IsFiniteMeasure μ] in
/-- A measure-preserving source transformation preserves the law of its
equivariant conditioning variable under the corresponding input relabeling. -/
theorem map_conditioning_invariant_of_measurePreserving
    (Y : Ω → B) (hY : Measurable Y) (T : Ω → Ω)
    (hT : MeasurePreserving T μ μ) (S : B ≃ᵐ B)
    (hYT : Y ∘ T =ᵐ[μ] S ∘ Y) :
    (μ.map Y).map S = μ.map Y := by
  rw [Measure.map_map S.measurable hY]
  calc
    μ.map (S ∘ Y) = μ.map (Y ∘ T) := Measure.map_congr hYT.symm
    _ = (μ.map T).map Y := (Measure.map_map hY hT.measurable).symm
    _ = μ.map Y := by rw [hT.map_eq]

/-- Actual source symmetry forces equality of the complete conditional
probability measures almost everywhere in the conditioning law. -/
theorem condDistrib_ae_invariant_of_measurePreserving
    (X : Ω → C) (Y : Ω → B) (hX : Measurable X) (hY : Measurable Y)
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (S : B ≃ᵐ B)
    (hXT : X ∘ T =ᵐ[μ] X) (hYT : Y ∘ T =ᵐ[μ] S ∘ Y) :
    (fun b => condDistrib X Y μ (S b)) =ᵐ[μ.map Y] condDistrib X Y μ := by
  have hsource := condDistrib_map (ν := μ) (f := T) (X := Y) (Y := X)
    hY.aemeasurable hX.aemeasurable hT.measurable.aemeasurable
  simp only [hT.map_eq] at hsource
  rw [condDistrib_congr hXT hYT, Measure.map_congr hYT,
    ← Measure.map_map S.measurable hY] at hsource
  have hpull : (fun b => condDistrib X Y μ (S b)) =ᵐ[μ.map Y]
      (fun b => condDistrib X (S ∘ Y) μ (S b)) :=
    ae_of_ae_map S.measurable.aemeasurable hsource
  exact hpull.trans (condDistrib_conditioning_reindex (μ := μ) X Y hX hY S)

/-- The kernel-pullback form is convenient for finite-group symmetrization. -/
theorem condDistrib_comap_ae_eq_of_measurePreserving
    (X : Ω → C) (Y : Ω → B) (hX : Measurable X) (hY : Measurable Y)
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (S : B ≃ᵐ B)
    (hXT : X ∘ T =ᵐ[μ] X) (hYT : Y ∘ T =ᵐ[μ] S ∘ Y) :
    (condDistrib X Y μ).comap S S.measurable =ᵐ[μ.map Y] condDistrib X Y μ :=
  condDistrib_ae_invariant_of_measurePreserving X Y hX hY T hT S hXT hYT

end SingletonTransfer.Structure
