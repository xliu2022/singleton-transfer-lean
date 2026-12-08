module

public import SingletonTransfer.Structure.SubsetArrayGlobalCoordinate

/-!
# Exact marginals after freezing the global coordinate

Fixing the global empty-face input does not change the pointwise naturality
of a subset model. The entire nonempty uniform product is preserved by
injective vertex restriction, so the frozen array laws have exactly the
same finite and infinite marginal consistency.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory
open scoped unitInterval

universe u v w
variable {k : ℕ} {U : Type u} {V : Type v} {C : Type w}

/-- Reading an injectively embedded family of actual nonempty uniform
coordinates preserves its entire product law. -/
theorem measurePreserving_nonemptyRelabel [DecidableEq V] (f : U ↪ V) :
    MeasurePreserving (nonemptyRelabel (k := k) (C := I) f)
      (nonemptyUniform k V) (nonemptyUniform k U) :=
  ⟨measurable_nonemptyRelabel f,
    Measure.map_infinitePi_infinitePi_of_inj (mapNonemptyFace f).injective⟩

namespace SubsetArrayModel

variable [MeasurableSpace C] [DecidableEq U] [DecidableEq V]

/-- Every embedded marginal of the true frozen sample law is its
corresponding frozen sample law, including finite vertex sets. -/
theorem frozenSampleLaw_map_relabel (M : SubsetArrayModel k C) (a : I) (f : U ↪ V) :
    (M.frozenSampleLaw a V).map (relabel f) = M.frozenSampleLaw a U := by
  have hcomp : relabel f ∘ M.frozenSample a = M.frozenSample a ∘ nonemptyRelabel f := by
    funext u
    exact (M.frozenSample_relabel f a u).symm
  rw [frozenSampleLaw,
    Measure.map_map (measurable_relabel f) (M.measurable_frozenSample_section a), hcomp,
    ← Measure.map_map (M.measurable_frozenSample_section a) (measurable_nonemptyRelabel f),
    (measurePreserving_nonemptyRelabel f).map_eq]
  rfl

omit [DecidableEq U] in
/-- Freezing the global coordinate preserves vertex exchangeability. -/
theorem frozenSampleLaw_exchangeable (M : SubsetArrayModel k C) (a : I) :
    IsExchangeable (M.frozenSampleLaw a V) :=
  fun p => M.frozenSampleLaw_map_relabel a p.toEmbedding

end SubsetArrayModel

end SingletonTransfer.Structure.ExchangeableArray
