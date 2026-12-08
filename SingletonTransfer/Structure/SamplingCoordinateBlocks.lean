module

public import SingletonTransfer.Structure.SamplingCoordinates
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Independent coordinate blocks and unused filler coordinates

These measure-preserving maps turn independent finite blocks into one finite
product. A partial injection of used coordinates is extended by distinct
fresh filler coordinates; hence unused faces do not create singular laws.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Sampling

open MeasureTheory Set Function
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

/-- Flattening independent finite rows gives the ordinary product law. -/
theorem measurePreserving_uncurry {J : Type u} {L : Type v} [Fintype J] [Fintype L]
    {Y : Type w} [MeasurableSpace Y] (ν : J → L → Measure Y)
    [∀ j l, IsProbabilityMeasure (ν j l)] :
    MeasurePreserving (Function.uncurry : (J → L → Y) → (J × L → Y))
      (Measure.pi fun j => Measure.pi (ν j)) (Measure.pi fun p : J × L => ν p.1 p.2) := by
  classical
  have hm : Measurable (Function.uncurry : (J → L → Y) → (J × L → Y)) := by
    apply Measurable.of_eval
    intro p
    exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hm, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i))]
  have heq : Function.uncurry ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun j : J => Set.pi Set.univ (fun l : L => s (j, l))) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.uncurry_apply_pair, Prod.forall]
  rw [heq, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : J × L => ν p.1 p.2 (s p))).symm

/-- Exchange the middle two factors of four independent coordinates. -/
theorem measurePreserving_shuffle {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) (τ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite τ] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ.prod ν).prod (ρ.prod τ)) ((μ.prod ρ).prod (ν.prod τ)) := by
  exact (measurePreserving_prodAssoc μ ρ (ν.prod τ)).symm.comp
    (((MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ρ ν τ)).comp
      (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap.prod
        (MeasurePreserving.id τ))).comp
        (((MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ν ρ τ).symm).comp
          (measurePreserving_prodAssoc μ ν (ρ.prod τ)))))

/-- Select previously allocated coordinates on the image of an injection and
fresh, distinct filler coordinates everywhere else. -/
def completionSelector {D : Type u} {S : Type v} {T : Type w}
    (f : D ↪ T) (g : D ↪ S) : T ↪ S ⊕ T where
  toFun t := if h : ∃ d, f d = t then Sum.inl (g (Classical.choose h)) else Sum.inr t
  inj' := by
    classical
    intro a b hab
    by_cases ha : ∃ d, f d = a <;> by_cases hb : ∃ d, f d = b
    · simp only [dite_eq_left ha, dite_eq_left hb, Sum.inl.injEq] at hab
      exact (Classical.choose_spec ha).symm.trans
        ((congrArg f (g.injective hab)).trans (Classical.choose_spec hb))
    · simp only [dite_eq_left ha, dite_eq_right hb, Sum.inl_ne_inr] at hab
    · simp only [dite_eq_right ha, dite_eq_left hb, Sum.inr_ne_inl] at hab
    · simpa only [dite_eq_right ha, dite_eq_right hb, Sum.inr.injEq] using hab

theorem completionSelector_apply_image {D : Type u} {S : Type v} {T : Type w}
    (f : D ↪ T) (g : D ↪ S) (d : D) : completionSelector f g (f d) = Sum.inl (g d) := by
  classical
  have h : ∃ a, f a = f d := ⟨d, rfl⟩
  change (if h' : ∃ a, f a = f d then Sum.inl (g (Classical.choose h')) else Sum.inr (f d)) = _
  rw [dite_eq_left h]
  exact congrArg (fun a => Sum.inl (g a)) (f.injective (Classical.choose_spec h))

end SingletonTransfer.Structure.Sampling
