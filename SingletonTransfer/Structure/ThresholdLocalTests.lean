module

public import SingletonTransfer.Structure.BooleanCubeTests
public import SingletonTransfer.Structure.MixedLawConvergence

/-!
# Every finite edge/low-pair truth table is a valid sampling test

This packages Lemma 4.1 for the actual local predicates used by the anchor
construction.  The finite side is an exact sum over all maps, with replacement;
the kernel side is the genuine vertex/face/edge-coin sample.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon MeasureTheory Filter
open scoped BigOperators Topology unitInterval
attribute [local instance] Classical.propDecidable

universe u v w
variable {r N : ℕ} {V : Type u} {T : Type v}
  [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]

def finiteThresholdBits (A : KGraph (r + 3) V) (endpoints : T → MomentAttachment.Pair V)
    (G : KGraph (r + 3) (Fin N)) (θ : ℝ) (f : V → Fin N) : A.edges ⊕ T → Bool
  | Sum.inl e => decide (e.val.image f ∈ G.edges)
  | Sum.inr i => decide (normalizedPairDegree G (f (endpoints i).val.1)
      (f (endpoints i).val.2) < θ)

def finiteLocalTest (A : KGraph (r + 3) V) (endpoints : T → MomentAttachment.Pair V)
    (G : KGraph (r + 3) (Fin N)) (θ : ℝ) (test : (A.edges ⊕ T → Bool) → ℝ) : ℝ :=
  (∑ f : V → Fin N, test (finiteThresholdBits A endpoints G θ f)) /
    (N : ℝ) ^ Fintype.card V

omit [Fintype V] in
theorem threshold_finiteMixedArray (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V) (G : KGraph (r + 3) (Fin N))
    (hN : 0 < N) (θ : ℝ) (f : V → Fin N) :
    CompactMoments.threshold (pairObservableIndices (T := T) A) θ
      (finiteMixedArray A endpoints G hN f) =
        CompactMoments.booleanPoint (finiteThresholdBits A endpoints G θ f) := by
  funext i
  cases i with
  | inl e =>
      apply Subtype.ext
      by_cases he : e.val.image f ∈ G.edges <;>
        simp [CompactMoments.threshold, pairObservableIndices, finiteMixedArray,
          CompactMoments.booleanPoint, finiteThresholdBits, he]
  | inr i =>
      by_cases hi : normalizedPairDegree G (f (endpoints i).val.1)
          (f (endpoints i).val.2) < θ <;>
        simp [CompactMoments.threshold, pairObservableIndices, finiteMixedArray,
          CompactMoments.booleanPoint, finiteThresholdBits, hi]

theorem integral_booleanExtension_finiteThreshold (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V) (G : KGraph (r + 3) (Fin N))
    (hN : 0 < N) (θ : ℝ) (test : (A.edges ⊕ T → Bool) → ℝ) :
    (∫ x, CompactMoments.booleanExtension test x
      ∂((finiteMixedLaw A endpoints G hN).map
        (CompactMoments.threshold (pairObservableIndices (T := T) A) θ) :
          Measure (A.edges ⊕ T → I))) = finiteLocalTest A endpoints G θ test := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  change (∫ x, CompactMoments.booleanExtension test x
    ∂((PMF.uniformOfFintype (V → Fin N)).toMeasure.map (finiteMixedArray A endpoints G hN)).map
      (CompactMoments.threshold (pairObservableIndices (T := T) A) θ)) = _
  rw [Measure.map_map (CompactMoments.measurable_threshold _ _)
    (measurable_finiteMixedArray A endpoints G hN)]
  rw [integral_map_of_stronglyMeasurable
    ((CompactMoments.measurable_threshold _ _).comp (measurable_finiteMixedArray A endpoints G hN))
    (CompactMoments.booleanExtension test).continuous.measurable.stronglyMeasurable,
    PMF.integral_eq_sum]
  simp only [Function.comp_apply, threshold_finiteMixedArray,
    CompactMoments.booleanExtension_booleanPoint, PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, smul_eq_mul, inv_mul_eq_div]
  rw [← Finset.sum_div]
  rfl

namespace Hypergraphon

variable {Ω : Type w} [MeasurableSpace Ω]

def sampleThresholdBits (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    (A : KGraph (r + 3) V) (endpoints : T → MomentAttachment.Pair V)
    (θ : ℝ) (x : SampleSpace (r + 3) V Ω) : A.edges ⊕ T → Bool
  | Sum.inl e => decide (W.sampleEdgeIndicator e.val x = 1)
  | Sum.inr i => decide (W.conditionalPairDensity μ (x.1.1 (endpoints i).val.1)
      (x.1.1 (endpoints i).val.2) (x.1.2 (MomentAttachment.pairFace endpoints i)) < θ)

def sampleLocalTest (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    (A : KGraph (r + 3) V) (endpoints : T → MomentAttachment.Pair V)
    (θ : ℝ) (test : (A.edges ⊕ T → Bool) → ℝ) : ℝ :=
  ∫ x, test (W.sampleThresholdBits μ A endpoints θ x) ∂sampleMeasure μ

theorem threshold_sampleMixedArray (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V) (θ : ℝ) (x : SampleSpace (r + 3) V Ω) :
    CompactMoments.threshold (pairObservableIndices (T := T) A) θ
      (W.sampleMixedArray μ A endpoints x) =
        CompactMoments.booleanPoint (W.sampleThresholdBits μ A endpoints θ x) := by
  funext i
  cases i with
  | inl e =>
      apply Subtype.ext
      simp only [CompactMoments.threshold, pairObservableIndices, Finset.mem_image,
        Sum.inr_ne_inl, and_false, exists_false, ite_false,
        sampleMixedArray, sampleThresholdBits, CompactMoments.booleanPoint,
        sampleEdgeIndicator_eq]
      split <;> simp_all
  | inr i =>
      by_cases hi : W.conditionalPairDensity μ (x.1.1 (endpoints i).val.1)
          (x.1.1 (endpoints i).val.2) (x.1.2 (MomentAttachment.pairFace endpoints i)) < θ <;>
        simp [CompactMoments.threshold, pairObservableIndices, sampleMixedArray,
          CompactMoments.booleanPoint, sampleThresholdBits, hi]

theorem integral_booleanExtension_sampleThreshold (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V) (θ : ℝ)
    (test : (A.edges ⊕ T → Bool) → ℝ) :
    (∫ x, CompactMoments.booleanExtension test x
      ∂((W.sampleMixedLaw μ A endpoints).map
        (CompactMoments.threshold (pairObservableIndices (T := T) A) θ) :
          Measure (A.edges ⊕ T → I))) = W.sampleLocalTest μ A endpoints θ test := by
  change (∫ x, CompactMoments.booleanExtension test x
    ∂((sampleMeasure μ).map (W.sampleMixedArray μ A endpoints)).map
      (CompactMoments.threshold (pairObservableIndices (T := T) A) θ)) = _
  rw [Measure.map_map (CompactMoments.measurable_threshold _ _)
    (W.measurable_sampleMixedArray μ A endpoints)]
  rw [integral_map_of_stronglyMeasurable
    ((CompactMoments.measurable_threshold _ _).comp (W.measurable_sampleMixedArray μ A endpoints))
    (CompactMoments.booleanExtension test).continuous.measurable.stronglyMeasurable]
  simp only [Function.comp_apply, threshold_sampleMixedArray,
    CompactMoments.booleanExtension_booleanPoint, sampleLocalTest]

theorem integrable_sampleLocalTest (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V) (θ : ℝ)
    (test : (A.edges ⊕ T → Bool) → ℝ) :
    Integrable (fun x => test (W.sampleThresholdBits μ A endpoints θ x)) (sampleMeasure μ) := by
  let F := BoundedContinuousFunction.mkOfCompact (CompactMoments.booleanExtension test)
  have he : (fun x => test (W.sampleThresholdBits μ A endpoints θ x)) =
      fun x => F (CompactMoments.threshold (pairObservableIndices (T := T) A) θ
        (W.sampleMixedArray μ A endpoints x)) := by
    funext x
    simp only [F, BoundedContinuousFunction.mkOfCompact_apply, threshold_sampleMixedArray,
      CompactMoments.booleanExtension_booleanPoint]
  rw [he]
  apply Integrable.mono' (integrable_const ‖F‖)
  · exact (F.continuous.measurable.comp ((CompactMoments.measurable_threshold _ _).comp
      (W.measurable_sampleMixedArray μ A endpoints))).aestronglyMeasurable
  · exact ae_of_all _ (fun x => F.norm_coe_le_norm _)

/-- Every prescribed finite truth table of edges and low pairs has the claimed
actual sampling limit.  This includes witnesses, part tests, and local errors. -/
theorem tendsto_finiteLocalTest (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V)
    (N : ℕ → ℕ) (G : (j : ℕ) → KGraph (r + 3) (Fin (N j)))
    (hN : Tendsto N atTop atTop)
    (hG : ∀ B : FiniteGraph (r + 3),
      Tendsto (fun j => finiteHomDensity B (G j)) atTop (nhds (W.homDensity μ B.2)))
    {κ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ᵐ x : Coordinates (r + 3) V Ω ∂coordinateMeasure μ, ∀ i : T,
      W.conditionalPairDensity μ (x.1 (endpoints i).val.1) (x.1 (endpoints i).val.2)
        (x.2 (MomentAttachment.pairFace endpoints i)) = 0 ∨
      κ ≤ W.conditionalPairDensity μ (x.1 (endpoints i).val.1) (x.1 (endpoints i).val.2)
        (x.2 (MomentAttachment.pairFace endpoints i)))
    (test : (A.edges ⊕ T → Bool) → ℝ) :
    Tendsto (fun j => finiteLocalTest A endpoints (G j) (κ / 2) test) atTop
      (nhds (W.sampleLocalTest μ A endpoints (κ / 2) test)) := by
  have hlaw := W.tendsto_thresholded_finiteMixedLaw μ A endpoints N G hN hG hκ hgap
  have htest := CompactMoments.tendsto_integral_booleanExtension hlaw test
  rw [W.integral_booleanExtension_sampleThreshold μ A endpoints (κ / 2) test] at htest
  apply htest.congr'
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
  have hj0 : 0 < N j := by omega
  rw [finiteMixedLawTotal_pos A endpoints (G j) hj0]
  exact integral_booleanExtension_finiteThreshold A endpoints (G j) hj0 (κ / 2) test

end Hypergraphon
end SingletonTransfer.Structure
