module

public import SingletonTransfer.Structure.SubsetArrayDisjointCopies
public import SingletonTransfer.Structure.MixtureIndependence
public import SingletonTransfer.Structure.ExchangeableArrayRepresentation
public import SingletonTransfer.Structure.InducedProfileRankedArray
public import SingletonTransfer.Structure.InducedProfileInfiniteIndependence
public import Mathlib.Probability.IdentDistrib

/-!
# Actual representation after removing the global coordinate

The actual ranked graph law of a finite hom-density limit is dissociated:
its induced arrays on disjoint embedded vertex sets are independent.  For
an actual subset model, the joint law of two such arrays is precisely two
frozen samples sharing only the empty-face coordinate.  The proved mixture
independence theorem therefore fixes that coordinate without changing the
whole array law.

Combining this with the proved rank representation gives a genuine model
for every limit profile using only nonempty independent subset coordinates.
No representation or conditional-independence assertion is an extra premise
in that endpoint.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open MeasureTheory ProbabilityTheory Function
open scoped unitInterval

namespace InducedProfile

variable {k : ℕ}

/-- The entire ranked graph arrays on disjoint vertex sets are independent,
including the deterministic lower-rank coordinates. -/
theorem rankedGraphLaw_indep_relabel (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (f g : ℕ ↪ ℕ) (hfg : ∀ m n, f m ≠ g n) :
    IndepFun (ExchangeableArray.relabel (k := k) (C := Bool) f)
      (ExchangeableArray.relabel g) (rankedGraphLaw p hp) := by
  have hi := (infiniteGraphLaw_indep_inducedArray p hp f g hfg).comp
    measurable_liftUniformArray measurable_liftUniformArray
  apply indepFun_of_identDistrib_pair hi
  refine ⟨((measurable_liftUniformArray.comp (measurable_inducedArray f)).prodMk
      (measurable_liftUniformArray.comp (measurable_inducedArray g))).aemeasurable,
    ((ExchangeableArray.measurable_relabel f).prodMk
      (ExchangeableArray.measurable_relabel g)).aemeasurable, ?_⟩
  rw [rankedGraphLaw,
    Measure.map_map ((ExchangeableArray.measurable_relabel f).prodMk
      (ExchangeableArray.measurable_relabel g)) measurable_liftUniformArray]
  apply congrArg (fun F => (infiniteGraphLaw p hp).map F)
  funext x
  exact Prod.ext (liftUniformArray_relabel f x) (liftUniformArray_relabel g x)

end InducedProfile

namespace ExchangeableArray.SubsetArrayModel

variable {k : ℕ} {C : Type*} [MeasurableSpace C]

/-- Actual independence of two disjoint self-restrictions of the model
implies independence of its two frozen samples under the shared-empty,
independent-nonempty product source. -/
theorem frozenSample_copies_indep_of_relabel_indep
    (M : SubsetArrayModel k C) (f g : ℕ ↪ ℕ) (hfg : ∀ m n, f m ≠ g n)
    (hind : IndepFun (relabel (k := k) (C := C) f) (relabel g)
      (M.infiniteSampleLaw ℕ)) :
    IndepFun
      (fun p : I × ((NonemptyFace k ℕ → I) × (NonemptyFace k ℕ → I)) =>
        M.frozenSample p.1 p.2.1)
      (fun p : I × ((NonemptyFace k ℕ → I) × (NonemptyFace k ℕ → I)) =>
        M.frozenSample p.1 p.2.2)
      ((volume : Measure I).prod ((nonemptyUniform k ℕ).prod (nonemptyUniform k ℕ))) := by
  apply indepFun_of_identDistrib_pair hind
  exact ⟨((measurable_relabel f).prodMk (measurable_relabel g)).aemeasurable,
    M.measurable_pairedFrozenSample.aemeasurable,
    M.infiniteSampleLaw_map_disjoint_copies f g hfg⟩

/-- Almost every fixed global input preserves the entire model law when
two disjoint induced copies of that law are actually independent. -/
theorem frozenSampleLaw_ae_eq_of_relabel_indep
    [MeasurableSpace.CountablyGenerated (Array k ℕ C)]
    (M : SubsetArrayModel k C) (f g : ℕ ↪ ℕ) (hfg : ∀ m n, f m ≠ g n)
    (hind : IndepFun (relabel (k := k) (C := C) f) (relabel g)
      (M.infiniteSampleLaw ℕ)) :
    (fun a => M.frozenSampleLaw a ℕ) =ᵐ[(volume : Measure I)]
      fun _ => M.infiniteSampleLaw ℕ := by
  have h := MixtureIndependence.sectionLaw_ae_eq_of_indep
    (volume : Measure I) (nonemptyUniform k ℕ) (uncurry M.frozenSample)
    M.measurable_frozenSample (M.frozenSample_copies_indep_of_relabel_indep f g hfg hind)
  rw [← M.infiniteSampleLaw_eq_global_mixture] at h
  exact h

/-- One fixed empty coordinate suffices for a model with genuinely
independent induced arrays on all disjoint embedded vertex sets. -/
theorem exists_frozenSampleLaw_eq_of_dissociated
    [MeasurableSpace.CountablyGenerated (Array k ℕ C)]
    (M : SubsetArrayModel k C)
    (hd : ∀ f g : ℕ ↪ ℕ, (∀ m n, f m ≠ g n) →
      IndepFun (relabel (k := k) (C := C) f) (relabel g) (M.infiniteSampleLaw ℕ)) :
    ∃ a : I, M.frozenSampleLaw a ℕ = M.infiniteSampleLaw ℕ := by
  let f : ℕ ↪ ℕ := Embedding.inl.trans Equiv.natSumNatEquivNat.toEmbedding
  let g : ℕ ↪ ℕ := Embedding.inr.trans Equiv.natSumNatEquivNat.toEmbedding
  have hfg : ∀ m n, f m ≠ g n := by
    intro m n h
    have hh : (Sum.inl m : ℕ ⊕ ℕ) = Sum.inr n :=
      Equiv.natSumNatEquivNat.injective h
    cases hh
  exact (M.frozenSampleLaw_ae_eq_of_relabel_indep f g hfg (hd f g hfg)).exists

end ExchangeableArray.SubsetArrayModel

namespace ExchangeableArray

variable {k : ℕ} {C : Type*}

/-- Every actual exchangeable dissociated array law has a concrete
subset-coordinate model whose one fixed empty input preserves the whole
law.  Both the model and the fixed input are conclusions. -/
theorem exists_frozenSubsetArrayModel [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    (μ : Measure (Array k ℕ C)) [IsProbabilityMeasure μ] (hμ : IsExchangeable μ)
    (hd : ∀ f g : ℕ ↪ ℕ, (∀ m n, f m ≠ g n) →
      IndepFun (relabel (k := k) (C := C) f) (relabel g) μ) :
    ∃ (M : SubsetArrayModel k C) (a : I),
      M.infiniteSampleLaw ℕ = μ ∧ M.frozenSampleLaw a ℕ = μ := by
  obtain ⟨M, hM⟩ := exists_subsetArrayModel μ hμ
  have hMd : ∀ f g : ℕ ↪ ℕ, (∀ m n, f m ≠ g n) →
      IndepFun (relabel (k := k) (C := C) f) (relabel g) (M.infiniteSampleLaw ℕ) := by
    intro f g hfg
    rw [hM]
    exact hd f g hfg
  obtain ⟨a, ha⟩ := M.exists_frozenSampleLaw_eq_of_dissociated hMd
  exact ⟨M, a, hM, ha.trans hM⟩

end ExchangeableArray

namespace InducedProfile

variable {k : ℕ}

/-- Every genuine finite hom-density limit has an actual ranked-array
representation with the global coordinate fixed.  The exact exchangeability
and dissociation premises are discharged by the constructed graph law. -/
theorem exists_frozenModel_rankedGraphLaw (p : HomProfile k) (hp : p ∈ limitProfiles k) :
    ∃ (M : ExchangeableArray.SubsetArrayModel k Bool) (a : I),
      M.infiniteSampleLaw ℕ = rankedGraphLaw p hp ∧
      M.frozenSampleLaw a ℕ = rankedGraphLaw p hp :=
  ExchangeableArray.exists_frozenSubsetArrayModel (rankedGraphLaw p hp)
    (rankedGraphLaw_exchangeable p hp) (rankedGraphLaw_indep_relabel p hp)

/-- Reading the uniform rank of the concrete model with one fixed empty
input recovers the entire original infinite graph law exactly. -/
theorem exists_frozenModel_infiniteGraphLaw (p : HomProfile k) (hp : p ∈ limitProfiles k) :
    ∃ (M : ExchangeableArray.SubsetArrayModel k Bool) (a : I),
      (M.frozenSampleLaw a ℕ).map readUniformArray = infiniteGraphLaw p hp := by
  obtain ⟨M, a, _, hM⟩ := exists_frozenModel_rankedGraphLaw p hp
  exact ⟨M, a, hM ▸ rankedGraphLaw_readUniformArray p hp⟩

end InducedProfile

end SingletonTransfer.Structure
