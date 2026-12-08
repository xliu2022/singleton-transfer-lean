module

public import SingletonTransfer.Structure.SamplingFirstMoment
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

/-!
# Homomorphism positivity for general measurable hypergraphons

The finite blowup inequality has an exponent independent of the host order.
Jensen's inequality applies it to actual finite samples. First-moment
convergence then gives the same quantitative inequality for the kernel.
No representation, atomlessness, or positivity-transfer assumption is used.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Filter Set
open scoped Topology

universe u
variable {k n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

theorem integral_finiteHomDensity_sample_pow_le (W : Hypergraphon k Ω)
    (A B : FiniteGraph k) (f : KGraph.Hom A.2 B.2)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n) :
    (∫ x : SampleSpace k (Fin n) Ω, finiteHomDensity B (W.sampleGraph x)
      ∂sampleMeasure μ) ^ ((max 1 A.1) ^ B.1) ≤
      (∫ x : SampleSpace k (Fin n) Ω, finiteHomDensity A (W.sampleGraph x)
        ∂sampleMeasure μ) := by
  let L := (max 1 A.1) ^ B.1
  have hpow : Integrable (fun x : SampleSpace k (Fin n) Ω =>
      finiteHomDensity B (W.sampleGraph x) ^ L) (sampleMeasure μ) := by
    apply integrable_of_range_unit ((W.measurable_finiteHomDensity_sample B).pow_const L)
    intro x
    have hx := finiteHomDensity_mem_Icc B (W.sampleGraph x) hn
    exact ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
  have hjensen :
      (∫ x : SampleSpace k (Fin n) Ω, finiteHomDensity B (W.sampleGraph x)
        ∂sampleMeasure μ) ^ L ≤
      ∫ x : SampleSpace k (Fin n) Ω, finiteHomDensity B (W.sampleGraph x) ^ L
        ∂sampleMeasure μ :=
    (convexOn_pow L).map_integral_le (continuous_id.pow L).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun x => (finiteHomDensity_mem_Icc B (W.sampleGraph x) hn).1)
      (W.integrable_finiteHomDensity_sample B μ) hpow
  exact hjensen.trans (integral_mono hpow (W.integrable_finiteHomDensity_sample A μ)
    (fun x => finiteHomDensity_pow_le_of_hom A B f (W.sampleGraph x) hn))

/-- The finite quantitative blowup bound holds for every genuine measurable
hypergraphon on an arbitrary probability space. -/
theorem homDensity_pow_le_of_hom (W : Hypergraphon k Ω)
    (A B : FiniteGraph k) (f : KGraph.Hom A.2 B.2)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    W.homDensity μ B.2 ^ ((max 1 A.1) ^ B.1) ≤ W.homDensity μ A.2 := by
  have hN : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  exact le_of_tendsto_of_tendsto'
    ((W.tendsto_integral_finiteHomDensity_sample B μ _ hN).pow _)
    (W.tendsto_integral_finiteHomDensity_sample A μ _ hN)
    (fun n => W.integral_finiteHomDensity_sample_pow_le A B f μ (Nat.succ_pos n))

/-- Lemma 2.1: positive density pulls backwards along any homomorphism. -/
theorem homDensity_pos_of_hom (W : Hypergraphon k Ω)
    (A B : FiniteGraph k) (f : KGraph.Hom A.2 B.2)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hB : 0 < W.homDensity μ B.2) :
    0 < W.homDensity μ A.2 :=
  (pow_pos hB _).trans_le (W.homDensity_pow_le_of_hom A B f μ)

theorem homDensity_eq_zero_of_hom (W : Hypergraphon k Ω)
    (A B : FiniteGraph k) (f : KGraph.Hom A.2 B.2)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hA : W.homDensity μ A.2 = 0) :
    W.homDensity μ B.2 = 0 := by
  apply le_antisymm _ (W.homDensity_nonneg μ B.2)
  by_contra h
  have hp := W.homDensity_pos_of_hom A B f μ (lt_of_not_ge h)
  simp only [hA, lt_self_iff_false] at hp

end SingletonTransfer.Structure.Hypergraphon
