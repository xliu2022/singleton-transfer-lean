module

public import SingletonTransfer.Structure.SamplingAttachmentPositivity
public import SingletonTransfer.Structure.AmbientFiniteObstruction

/-!
# The ambient sampling lemma for the actual manuscript forbidden graph

Independent absolutely continuous vertex laws and positive conditional pair
densities allow simultaneous finite pair attachments. The finite catalogue
then forces the exact forbidden graph, contradicting genuine kernel freeness.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Filter KGraph Palette
open scoped BigOperators unitInterval

universe u v w z
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {U : Type v} {V : Type w} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

attribute [local instance] Classical.propDecidable

/-- Any finite obstruction forced by completing every old pair is excluded
almost surely by positive conditional pair probabilities and actual hom-freeness. -/
theorem ae_sampleGraph_not_bad (W : Hypergraphon (n+3) Ω) (H : KGraph (n+3) U)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hH : W.homDensity μ H = 0)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ)
    (hpairs : ∀ᵐ (x : Coordinates (n+3) V Ω) ∂coordinateMeasureWith ν,
      ∀ p : PairAttachment.Pair V,
        0 < W.conditionalPairDensity μ (x.1 p.val.1) (x.1 p.val.2)
          (x.2 (PairAttachment.pairFace p)))
    (Bad : KGraph (n+3) V → Prop)
    (hBad : ∀ Q, Bad Q → Nonempty (KGraph.Hom H (PairAttachment.graph Q))) :
    ∀ᵐ x ∂sampleMeasureWith ν, ¬Bad (W.sampleGraph x) := by
  have hQ (Q : KGraph (n+3) V) :
      ∀ᵐ x : SampleSpace (n+3) V Ω ∂sampleMeasureWith ν,
        Bad Q → W.sampleGraph x ≠ Q := by
    by_cases hbad : Bad Q
    · obtain ⟨f⟩ := hBad Q hbad
      have hzero : (∫ x, W.homIntegrand Q x ∂coordinateMeasureWith ν) = 0 := by
        apply le_antisymm _ (integral_nonneg (W.homIntegrand_nonneg Q))
        by_contra h
        have hpos := PairAttachment.homDensity_graph_pos W Q μ ν hν (lt_of_not_ge h) hpairs
        have hHpos := W.homDensity_pos_of_graphHom f μ hpos
        simp only [hH, lt_self_iff_false] at hHpos
      have hmap : ∀ᵐ x ∂sampleMeasureWith ν,
          W.homMapIndicator Q (Function.Embedding.refl V) x = 0 := by
        apply (integral_eq_zero_iff_of_nonneg
          (fun x => (W.homMapIndicator_range Q _ x).1)
          (W.integrable_homMapIndicator_with Q _ ν)).mp
        rw [integral_homMapIndicator_refl_with, hzero]
      filter_upwards [hmap] with x hx
      intro _ heq
      have hp : ∀ e ∈ Q.edges,
          e.image (Function.Embedding.refl V) ∈ (W.sampleGraph x).edges := by
        intro e he
        change e.image (fun v : V => v) ∈ (W.sampleGraph x).edges
        simpa [heq] using he
      rw [homMapIndicator_eq, ite_eq_left hp] at hx
      norm_num at hx
    · exact Filter.Eventually.of_forall (fun _ h => (hbad h).elim)
  filter_upwards [ae_all_iff.mpr hQ] with x hx
  intro hbad
  exact hx (W.sampleGraph x) hbad rfl

/-- Pair positivity stated for the full sample is exactly the condition on
its exposed shared coordinates; the independent edge coins have total mass one. -/
theorem ae_pair_positive_of_full_sample (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (hpairs : ∀ᵐ (x : SampleSpace (n+3) V Ω) ∂sampleMeasureWith ν,
      ∀ p : PairAttachment.Pair V,
        0 < W.conditionalPairDensity μ (x.1.1 p.val.1) (x.1.1 p.val.2)
          (x.1.2 (PairAttachment.pairFace p))) :
    ∀ᵐ (x : Coordinates (n+3) V Ω) ∂coordinateMeasureWith ν,
      ∀ p : PairAttachment.Pair V,
        0 < W.conditionalPairDensity μ (x.1 p.val.1) (x.1 p.val.2)
          (x.2 (PairAttachment.pairFace p)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod hpairs] with x hx
  obtain ⟨_, h⟩ := hx.exists
  exact h

variable {ι : Type v} {C : ι → Type z}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Lemma 3.4, with the exact finite forbidden graph and all actual sampling
laws. The only analytic premise beyond freeness is the manuscript's positive
conditional pair-density hypothesis. -/
theorem ambient_sampling (F : ∀ i, KGraph (n+3) (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q)
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hH : W.homDensity μ (forbiddenGraph F hF (by omega) q hq) = 0)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ)
    (hpairs : ∀ᵐ (x : SampleSpace (n+3) V Ω) ∂sampleMeasureWith ν,
      ∀ p : PairAttachment.Pair V,
        0 < W.conditionalPairDensity μ (x.1.1 p.val.1) (x.1.1 p.val.2)
          (x.1.2 (PairAttachment.pairFace p)))
    (weights : V → ℝ) (hweights : IsProbabilityWeight weights) :
    ∀ᵐ x ∂sampleMeasureWith ν,
      catalogueGamma (n+3) q + ((n+3).choose 2 : ℝ) / ((q^2 : ℕ) : ℝ) <
        weightedValue (W.sampleGraph x).toPalette weights →
      RootClass (fun i => (F i).toPalette) q (W.sampleGraph x).toPalette := by
  have hnot := W.ae_sampleGraph_not_bad (forbiddenGraph F hF (by omega) q hq) μ hH ν hν
    (W.ae_pair_positive_of_full_sample μ ν hpairs)
    (fun Q => catalogueGamma (n+3) q + ((n+3).choose 2 : ℝ) / ((q^2 : ℕ) : ℝ) <
      weightedValue Q.toPalette weights ∧ ¬ RootClass (fun i => (F i).toPalette) q Q.toPalette)
    (fun Q hQ => forbiddenGraph_hom_of_dense_nonroot_pairCovered F hF (by omega)
      q hq Q hweights hQ.1 hQ.2 (PairAttachment.graph Q)
      (PairAttachment.inclusion Q) (PairAttachment.coversPairs Q))
  filter_upwards [hnot] with x hx
  intro hdense
  by_contra hout
  exact hx ⟨hdense, hout⟩

end SingletonTransfer.Structure.Hypergraphon
