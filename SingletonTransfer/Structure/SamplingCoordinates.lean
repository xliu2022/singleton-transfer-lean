module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FunProp

/-!
# Restriction to a finite collection of independent coordinates

Injective relabelling of coordinates has the expected product law. This is
the integration rule for restricting a sample to a subset of labels and for
discarding coordinates unused by an edge product.
-/

@[expose] public section

namespace SingletonTransfer.Structure.Sampling

open MeasureTheory ProbabilityTheory Filter Set

universe u v w

/-- Projecting an independent product onto injectively selected coordinates
preserves its corresponding product probability law. -/
theorem measurePreserving_coordinateRestriction
    {I : Type u} {J : Type v} [Fintype I] [Fintype J]
    {Y : J → Type w} [∀ j, MeasurableSpace (Y j)]
    (ν : ∀ j, Measure (Y j)) [∀ j, IsProbabilityMeasure (ν j)] (f : I ↪ J) :
    MeasurePreserving (fun (x : ∀ j, Y j) i => x (f i))
      (Measure.pi ν) (Measure.pi fun i => ν (f i)) := by
  have hind : iIndepFun (fun i (x : ∀ j, Y j) => x (f i)) (Measure.pi ν) :=
    (iIndepFun_pi (fun j => (measurable_id : Measurable (id : Y j → Y j)).aemeasurable)).precomp
      f.injective
  refine ⟨by fun_prop, ?_⟩
  have hmap := hind.map_fun_eq_pi_map (fun i => (measurable_pi_apply (f i)).aemeasurable)
  have heval : ∀ i, (Measure.pi ν).map (fun x => x (f i)) = ν (f i) :=
    fun i => (measurePreserving_eval ν (f i)).map_eq
  simpa only [heval] using hmap

/-- A measurable integrand depending on only an injectively selected group of
coordinates can be integrated over just those coordinates. -/
theorem integral_coordinateRestriction
    {I : Type u} {J : Type v} [Fintype I] [Fintype J]
    {Y : J → Type w} [∀ j, MeasurableSpace (Y j)]
    (ν : ∀ j, Measure (Y j)) [∀ j, IsProbabilityMeasure (ν j)] (f : I ↪ J)
    {g : (∀ i, Y (f i)) → ℝ} (hg : Measurable g) :
    (∫ x, g (fun i => x (f i)) ∂Measure.pi ν) =
      ∫ y, g y ∂Measure.pi (fun i => ν (f i)) := by
  have hmp := measurePreserving_coordinateRestriction ν f
  rw [← hmp.map_eq]
  exact (integral_map_of_stronglyMeasurable hmp.measurable hg.stronglyMeasurable).symm

end SingletonTransfer.Structure.Sampling
