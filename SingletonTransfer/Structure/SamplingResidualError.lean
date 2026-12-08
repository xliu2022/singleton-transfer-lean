module

public import SingletonTransfer.Structure.SamplingWeightedExpectation
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Only collisions among residual labels cost expected density

Repeated zero-class labels already have zero kernel integral. Consequently
the difference between mixture density and the expected sampled density is
charged only to collisions in the designated residual labels.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling WeightedKernel Filter
open scoped BigOperators Topology

universe u v
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

/-- The exact error is bounded by the residual collision mass. The premise
about repeated nonresidual labels concerns the actual independently sampled
kernel integral, rather than a postulated auxiliary density. -/
theorem mixture_sub_integral_weightedValue_mem_Icc (W : Hypergraphon k Ω)
    (weights : V → ℝ) (hw : Palette.IsProbabilityWeight weights)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (R : Set V)
    (hzero : ∀ (f : Fin k → V) (i j : Fin k), i ≠ j → f i = f j → f i ∉ R →
      W.averagedEdgeValue ν f = 0) :
    W.edgeDensity (mixtureMeasure weights ν) -
      (∫ x, Palette.weightedValue (W.sampleGraph x).toPalette weights ∂sampleMeasureWith ν) ∈
        Set.Icc 0 (Palette.collisionMass (k := k) R weights) := by
  rw [edgeDensity_mixtureMeasure W weights hw ν, integral_weightedValue_sample_with,
    ← mean_sub]
  have hprob := isProbabilityWeight_pi (fun _ : Fin k => hw)
  have hpoint0 (f : Fin k → V) :
      0 ≤ W.averagedEdgeValue ν f - (if Function.Injective f then W.averagedEdgeValue ν f else 0) := by
    split_ifs
    · simp
    · simpa only [sub_zero] using (W.averagedEdgeValue_range ν f).1
  have hpoint1 (f : Fin k → V) :
      W.averagedEdgeValue ν f - (if Function.Injective f then W.averagedEdgeValue ν f else 0) ≤
        if ∃ i j : Fin k, i ≠ j ∧ f i = f j ∧ f i ∈ R then (1 : ℝ) else 0 := by
    by_cases hf : Function.Injective f
    · rw [ite_eq_left hf, sub_self]
      split_ifs <;> norm_num
    · rw [ite_eq_right hf, sub_zero]
      by_cases hb : ∃ i j : Fin k, i ≠ j ∧ f i = f j ∧ f i ∈ R
      · rw [ite_eq_left hb]
        exact (W.averagedEdgeValue_range ν f).2
      · rw [ite_eq_right hb]
        obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hf
        have hnot : f i ∉ R := fun h => hb ⟨i, j, hne, heq, h⟩
        rw [hzero f i j hne heq hnot]
  refine ⟨mean_nonneg hprob.1 hpoint0, ?_⟩
  apply (mean_mono hprob.1 hpoint1).trans_eq
  unfold mean piWeight Palette.collisionMass
  apply Finset.sum_congr rfl
  intro f _
  by_cases hb : ∃ i j : Fin k, i ≠ j ∧ f i = f j ∧ f i ∈ R
  · simp only [hb, ite_true, mul_one]
  · simp only [hb, ite_false, mul_zero]

/-- A maximum residual label weight gives a uniform birthday bound. This is
enough for convergence even while the number of zero classes grows. -/
theorem mixture_sub_integral_weightedValue_le (W : Hypergraphon k Ω)
    (weights : V → ℝ) (hw : Palette.IsProbabilityWeight weights)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (R : Set V)
    (hzero : ∀ (f : Fin k → V) (i j : Fin k), i ≠ j → f i = f j → f i ∉ R →
      W.averagedEdgeValue ν f = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : ∀ v ∈ R, weights v ≤ δ) :
    0 ≤ W.edgeDensity (mixtureMeasure weights ν) -
        (∫ x, Palette.weightedValue (W.sampleGraph x).toPalette weights ∂sampleMeasureWith ν) ∧
      W.edgeDensity (mixtureMeasure weights ν) -
        (∫ x, Palette.weightedValue (W.sampleGraph x).toPalette weights ∂sampleMeasureWith ν) ≤
          (k.choose 2 : ℝ) * δ := by
  have h := W.mixture_sub_integral_weightedValue_mem_Icc weights hw ν R hzero
  exact ⟨h.1, h.2.trans (Palette.collisionMass_le_choose R hw hδ hsmall)⟩

/-- The actual first moments converge for varying finite label spaces once
their mixture densities converge and their residual weights vanish. -/
theorem tendsto_integral_weightedValue_sample_of_residual_error
    (W : Hypergraphon k Ω) (L : ℕ → Type v) [∀ j, Fintype (L j)] [∀ j, DecidableEq (L j)]
    (weights : ∀ j, L j → ℝ) (hw : ∀ j, Palette.IsProbabilityWeight (weights j))
    (ν : ∀ j, L j → Measure Ω) [∀ j i, IsProbabilityMeasure (ν j i)]
    (R : ∀ j, Set (L j))
    (hzero : ∀ j (f : Fin k → L j) (a b : Fin k), a ≠ b → f a = f b → f a ∉ R j →
      W.averagedEdgeValue (ν j) f = 0)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 ≤ δ j) (hsmall : ∀ j v, v ∈ R j → weights j v ≤ δ j)
    (hδlim : Tendsto δ atTop (𝓝 0)) {β : ℝ}
    (hmix : Tendsto (fun j => W.edgeDensity (mixtureMeasure (weights j) (ν j))) atTop (𝓝 β)) :
    Tendsto (fun j => ∫ x : SampleSpace k (L j) Ω,
      Palette.weightedValue (W.sampleGraph x).toPalette (weights j) ∂sampleMeasureWith (ν j))
      atTop (𝓝 β) := by
  have herr : Tendsto (fun j => (k.choose 2 : ℝ) * δ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hδlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using hmix.sub herr) hmix
  · intro j
    have h := W.mixture_sub_integral_weightedValue_le (weights j) (hw j) (ν j) (R j)
      (hzero j) (hδ j) (hsmall j)
    linarith only [h.2]
  · intro j
    have h := W.mixture_sub_integral_weightedValue_le (weights j) (hw j) (ν j) (R j)
      (hzero j) (hδ j) (hsmall j)
    linarith only [h.1]

end SingletonTransfer.Structure.Hypergraphon
