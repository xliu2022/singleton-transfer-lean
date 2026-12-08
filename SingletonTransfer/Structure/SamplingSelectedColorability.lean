module

public import SingletonTransfer.Structure.SamplingSelectedAttachment
public import SingletonTransfer.Structure.MultiColorabilitySampling

/-!
# Colorability of actual selectively completed samples

A finite sampled graph almost surely has a positive homomorphism integral
under the sampling vertex laws.  Selected positive conditional pair densities
therefore give a genuine positive-density attachment.  If that actual graph
has order at most the forbidden-family bound, it has a homomorphism to one
of the listed templates.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Filter KGraph

universe u v w
variable {k m : ℕ} {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
variable {V : Type w} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

/-- The actual finite sample almost surely has a positive base integral.
This remains valid for different probability laws at different vertices. -/
theorem ae_sampleGraph_homIntegral_pos (W : Hypergraphon k Ω)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    ∀ᵐ x ∂sampleMeasureWith ν,
      0 < ∫ y, W.homIntegrand (W.sampleGraph x) y ∂coordinateMeasureWith ν := by
  have hQ (Q : KGraph k V) : ∀ᵐ x ∂sampleMeasureWith ν,
      W.sampleGraph x = Q → 0 < ∫ y, W.homIntegrand Q y ∂coordinateMeasureWith ν := by
    by_cases hpos : 0 < ∫ y, W.homIntegrand Q y ∂coordinateMeasureWith ν
    · exact Filter.Eventually.of_forall (fun _ _ => hpos)
    · have hzero : (∫ y, W.homIntegrand Q y ∂coordinateMeasureWith ν) = 0 :=
        le_antisymm (le_of_not_gt hpos) (integral_nonneg (W.homIntegrand_nonneg Q))
      have hmap : ∀ᵐ x ∂sampleMeasureWith ν,
          W.homMapIndicator Q (Function.Embedding.refl V) x = 0 := by
        apply (integral_eq_zero_iff_of_nonneg
          (fun x => (W.homMapIndicator_range Q _ x).1)
          (W.integrable_homMapIndicator_with Q _ ν)).mp
        rw [integral_homMapIndicator_refl_with, hzero]
      filter_upwards [hmap] with x hx
      intro heq
      have hp : ∀ e ∈ Q.edges,
          e.image (Function.Embedding.refl V) ∈ (W.sampleGraph x).edges := by
        intro e he
        change e.image (fun v : V => v) ∈ (W.sampleGraph x).edges
        simpa [heq] using he
      rw [homMapIndicator_eq, ite_eq_left hp] at hx
      norm_num at hx
  filter_upwards [ae_all_iff.mpr hQ] with x hx
  exact hx (W.sampleGraph x) rfl

namespace PairAttachment

/-- The retained full fresh-vertex space fits the actual family bound when
the base contains at most an anchor and three additional vertices. -/
theorem card_vertex_le_bound_of_card_le (Q : KGraph 3 V)
    (hm : 2 ≤ m) (hcard : Fintype.card V ≤ m+3) :
    Fintype.card (Vertex 0 V) ≤ MultiColorability.bound m := by
  have hc := card_vertex_le_square Q
  have hchoose := Nat.choose_le_choose 2 (show 3 ≤ m+1 by omega)
  norm_num at hchoose
  have hs : (Fintype.card V)^2 ≤ (m+3)^2 := by gcongr
  unfold MultiColorability.bound BoundedColorability.bound
  omega

end PairAttachment

/-- A positive base event and positive selected completions force an actual
template homomorphism of the selected attachment. -/
theorem exists_template_hom_graphOn_of_pos
    (T : ι → KGraph 3 (Fin m)) (W : Hypergraphon 3 Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hF : ∀ i, W.homDensity μ (MultiColorability.family T i) = 0)
    (Q : KGraph 3 V) (R : Finset (PairAttachment.Pair V))
    (hn : Fintype.card (PairAttachment.Vertex 0 V) ≤ MultiColorability.bound m)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ)
    (hbase : 0 < ∫ x, W.homIntegrand Q x ∂coordinateMeasureWith ν)
    (hpairs : ∀ᵐ x : Coordinates 3 V Ω ∂coordinateMeasureWith ν, ∀ p ∈ R,
      0 < W.conditionalPairDensity μ (x.1 p.val.1) (x.1 p.val.2)
        (x.2 (PairAttachment.pairFace p))) :
    ∃ i, Nonempty (KGraph.Hom (PairAttachment.graphOn Q R) (T i)) :=
  W.exists_template_hom_of_pos T μ hF (PairAttachment.graphOn Q R) hn
    (PairAttachment.homDensity_graphOn_pos W Q R μ ν hν hbase hpairs)

/-- Almost every actual base sample has a selected attachment colorable by
one of the templates.  All hypotheses concern the genuine sampling laws. -/
theorem ae_sampleGraph_attachment_colorable
    (T : ι → KGraph 3 (Fin m)) (W : Hypergraphon 3 Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hF : ∀ i, W.homDensity μ (MultiColorability.family T i) = 0)
    (R : Finset (PairAttachment.Pair V))
    (hn : Fintype.card (PairAttachment.Vertex 0 V) ≤ MultiColorability.bound m)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ)
    (hpairs : ∀ᵐ x : Coordinates 3 V Ω ∂coordinateMeasureWith ν, ∀ p ∈ R,
      0 < W.conditionalPairDensity μ (x.1 p.val.1) (x.1 p.val.2)
        (x.2 (PairAttachment.pairFace p))) :
    ∀ᵐ x ∂sampleMeasureWith ν,
      ∃ i, Nonempty (KGraph.Hom (PairAttachment.graphOn (W.sampleGraph x) R) (T i)) := by
  filter_upwards [W.ae_sampleGraph_homIntegral_pos ν] with x hx
  exact W.exists_template_hom_graphOn_of_pos T μ hF (W.sampleGraph x) R hn ν hν hx hpairs

/-- Independent edge coins do not alter the selected pair positivity condition. -/
theorem ae_selected_pair_positive_of_full_sample {n : ℕ}
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    (R : Finset (PairAttachment.Pair V))
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (hpairs : ∀ᵐ x : SampleSpace (n+3) V Ω ∂sampleMeasureWith ν, ∀ p ∈ R,
      0 < W.conditionalPairDensity μ (x.1.1 p.val.1) (x.1.1 p.val.2)
        (x.1.2 (PairAttachment.pairFace p))) :
    ∀ᵐ x : Coordinates (n+3) V Ω ∂coordinateMeasureWith ν, ∀ p ∈ R,
      0 < W.conditionalPairDensity μ (x.1 p.val.1) (x.1 p.val.2)
        (x.2 (PairAttachment.pairFace p)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod hpairs] with x hx
  obtain ⟨_, h⟩ := hx.exists
  exact h

end SingletonTransfer.Structure.Hypergraphon
