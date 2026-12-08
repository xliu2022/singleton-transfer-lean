module

public import SingletonTransfer.Structure.SamplingDisjointKernel
public import SingletonTransfer.Structure.SamplingHomFreeWith

/-! # Disjoint finite graph events with different actual vertex laws -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling KGraph Function Filter
open scoped unitInterval

attribute [local instance] Classical.propDecidable

universe u v w
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {U : Type v} {V : Type w} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

theorem measurePreserving_disjoint_restrictions_with
    (ν : U → Measure Ω) (ξ : V → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ξ i)] :
    MeasurePreserving (fun x : Coordinates k (U ⊕ V) Ω =>
      (restrict Function.Embedding.inl x, restrict Function.Embedding.inr x))
      (coordinateMeasureWith (Sum.elim ν ξ))
      ((coordinateMeasureWith ν).prod (coordinateMeasureWith ξ)) := by
  let : ∀ i, IsProbabilityMeasure (Sum.elim ν ξ i) := fun i => by
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have hvertex := measurePreserving_sumPiEquivProdPi (Sum.elim ν ξ)
  have hface := (measurePreserving_sumPiEquivProdPi
    (fun _ : AuxFace k U ⊕ AuxFace k V => (volume : Measure I))).comp
      (measurePreserving_coordinateRestriction
        (fun _ : AuxFace k (U ⊕ V) => (volume : Measure I)) disjointFaceEmbedding)
  exact (measurePreserving_shuffle (Measure.pi ν) (Measure.pi ξ)
    (Measure.pi (fun _ : AuxFace k U => (volume : Measure I)))
    (Measure.pi (fun _ : AuxFace k V => (volume : Measure I)))).comp (hvertex.prod hface)

theorem integral_homIntegrand_disjointSum_with (hk : 0 < k) (W : Hypergraphon k Ω)
    (A : KGraph k U) (B : KGraph k V) (ν : U → Measure Ω) (ξ : V → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ξ i)] :
    (∫ x, W.homIntegrand (A.disjointSum B) x ∂coordinateMeasureWith (Sum.elim ν ξ)) =
      (∫ x, W.homIntegrand A x ∂coordinateMeasureWith ν) *
        (∫ x, W.homIntegrand B x ∂coordinateMeasureWith ξ) := by
  have hm := measurePreserving_disjoint_restrictions_with (k := k) ν ξ
  have hf : Measurable (fun p : Coordinates k U Ω × Coordinates k V Ω =>
      W.homIntegrand A p.1 * W.homIntegrand B p.2) :=
    ((W.measurable_homIntegrand A).comp measurable_fst).mul
      ((W.measurable_homIntegrand B).comp measurable_snd)
  have he := integral_map_of_stronglyMeasurable
    (μ := coordinateMeasureWith (Sum.elim ν ξ)) hm.measurable hf.stronglyMeasurable
  rw [hm.map_eq, integral_prod_mul] at he
  simpa only [homIntegrand_disjointSum hk] using he.symm

omit [Fintype U] [DecidableEq U] in
/-- An actually occurring finite graph has positive conditional homomorphism
density almost surely.  This includes every isolated vertex of the sample. -/
theorem ae_sampleGraph_homIntegrand_integral_pos (W : Hypergraphon k Ω)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    ∀ᵐ x ∂sampleMeasureWith ν,
      0 < ∫ y, W.homIntegrand (W.sampleGraph x) y ∂coordinateMeasureWith ν := by
  have hQ (Q : KGraph k V) : ∀ᵐ x ∂sampleMeasureWith ν,
      W.sampleGraph x = Q → 0 < ∫ y, W.homIntegrand Q y ∂coordinateMeasureWith ν := by
    by_cases hpos : 0 < ∫ y, W.homIntegrand Q y ∂coordinateMeasureWith ν
    · exact Filter.Eventually.of_forall (fun _ _ => hpos)
    have hz : (∫ y, W.homIntegrand Q y ∂coordinateMeasureWith ν) = 0 :=
      le_antisymm (le_of_not_gt hpos) (integral_nonneg (W.homIntegrand_nonneg Q))
    have hmap : ∀ᵐ x ∂sampleMeasureWith ν,
        W.homMapIndicator Q (Function.Embedding.refl V) x = 0 := by
      apply (integral_eq_zero_iff_of_nonneg
        (fun x => (W.homMapIndicator_range Q _ x).1)
        (W.integrable_homMapIndicator_with Q _ ν)).mp
      rw [integral_homMapIndicator_refl_with, hz]
    filter_upwards [hmap] with x hx heq
    have hp : ∀ e ∈ Q.edges,
        e.image (Function.Embedding.refl V) ∈ (W.sampleGraph x).edges := by
      intro e he
      change e.image (fun v : V => v) ∈ (W.sampleGraph x).edges
      simpa [heq] using he
    rw [homMapIndicator_eq, ite_eq_left hp] at hx
    norm_num at hx
  filter_upwards [ae_all_iff.mpr hQ] with x hx
  exact hx (W.sampleGraph x) rfl

end SingletonTransfer.Structure.Hypergraphon
