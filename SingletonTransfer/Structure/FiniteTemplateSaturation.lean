module

public import SingletonTransfer.Structure.FiniteTemplateConditionalProfile

/-! # Equality in the genuine finite-template edge bound saturates every cell -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Palette WeightedKernel
open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]

theorem averagedEdgeValue_eq_binary_of_density (W : Hypergraphon k Ω)
    (T : FiniteWeightedTemplate k) (ν : Fin T.classCount → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] (μ : Measure Ω)
    (hmix : mixtureMeasure T.weight ν = μ)
    (hmissing : ∀ f : Fin k → Fin T.classCount, f ∉ T.palette.tuples →
      W.averagedEdgeValue ν f = 0)
    (hext : W.edgeDensity μ = weightedValue T.palette T.weight) :
    ∀ f : Fin k → Fin T.classCount,
      W.averagedEdgeValue ν f = if f ∈ T.palette.tuples then 1 else 0 := by
  let cap (f : Fin k → Fin T.classCount) : ℝ := if f ∈ T.palette.tuples then 1 else 0
  have hle (f : Fin k → Fin T.classCount) : W.averagedEdgeValue ν f ≤ cap f := by
    by_cases hf : f ∈ T.palette.tuples
    · simpa only [cap, ite_eq_left hf] using (W.averagedEdgeValue_range ν f).2
    · simp only [cap, ite_eq_right hf, hmissing f hf, le_refl]
  have hw : IsProbabilityWeight T.weight := ⟨fun i => (T.positive i).le, T.sum_one⟩
  have hsum : W.edgeDensity μ = ∑ f : Fin k → Fin T.classCount,
      (∏ a, T.weight (f a)) * W.averagedEdgeValue ν f := by
    have he := W.edgeDensity_mixtureMeasure T.weight hw ν
    rw [hmix] at he
    exact he
  have hcap : (∑ f : Fin k → Fin T.classCount, (∏ a, T.weight (f a)) * cap f) =
      weightedValue T.palette T.weight := by
    simp only [cap, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, weightedValue,
      Finset.univ_inter]
  have hnonneg (f : Fin k → Fin T.classCount) (_ : f ∈ Finset.univ) :
      0 ≤ (∏ a, T.weight (f a)) * (cap f - W.averagedEdgeValue ν f) :=
    mul_nonneg (Finset.prod_nonneg (fun a _ => (T.positive (f a)).le))
      (sub_nonneg.mpr (hle f))
  have hsumzero : (∑ f : Fin k → Fin T.classCount,
      (∏ a, T.weight (f a)) * (cap f - W.averagedEdgeValue ν f)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hcap, ← hsum, hext, sub_self]
  intro f
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsumzero f (Finset.mem_univ _)
  have hp : 0 < ∏ a, T.weight (f a) := Finset.prod_pos (fun a _ => T.positive (f a))
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hp))).symm

theorem homProfile_eq_template_of_zero_missing_cells (W : Hypergraphon k Ω)
    (T : FiniteWeightedTemplate k) (ν : Fin T.classCount → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hmix : mixtureMeasure T.weight ν = μ)
    (hmissing : ∀ f : Fin k → Fin T.classCount, f ∉ T.palette.tuples →
      W.averagedEdgeValue ν f = 0)
    (hext : W.edgeDensity μ = weightedValue T.palette T.weight) :
    W.homProfile μ = T.profile :=
  W.homProfile_eq_template_of_binary_averages T ν μ hmix
    (W.averagedEdgeValue_eq_binary_of_density T ν μ hmix hmissing hext)

end SingletonTransfer.Structure.Hypergraphon
