module

public import SingletonTransfer.Structure.TransversalExhaustion
public import SingletonTransfer.Structure.ZeroClassSampleCollision
public import SingletonTransfer.Structure.SamplingConvergence

/-!
# Actual first moments and `L¹` convergence of zero-class transversals

The vertex laws, the weights, and the retained-region mixtures in these
statements are the explicit conditional constructions. Repeated class
labels contribute zero; the residual labels have vanishing maximum weight.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Filter Set
open scoped Topology

universe u v w z
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {J : Type v} [Countable J]

attribute [local instance] Classical.propDecidable

/-- The actual random weighted density of the finite class-plus-residual sample. -/
def zeroClassSampleScore (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    (A : J → Set Ω) (S : Finset J) (N : ℕ)
    (x : SampleSpace (n+3) (S ⊕ Fin N) Ω) : ℝ :=
  Palette.weightedValue (W.sampleGraph x).toPalette (zeroClassSampleWeight μ A S N)

/-- The true expected densities of finite zero-class transversals approach
the edge density of the original kernel. -/
theorem tendsto_zeroClassSample_firstMoment (W : Hypergraphon (n+3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : J → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (S : ℕ → Finset J) (hS : ∀ j, 0 < μ.real (zeroClassTruncation A (S j)))
    (hmass : Tendsto (fun j => μ.real (zeroClassTruncation A (S j))) atTop (𝓝 1)) :
    Tendsto (fun j => ∫ x,
      W.zeroClassSampleScore μ A (S j) (zeroClassResidualCount μ A j) x
      ∂sampleMeasureWith (zeroClassSampleLaw μ A (S j) (zeroClassResidualCount μ A j)))
      atTop (𝓝 (W.edgeDensity μ)) := by
  let N := zeroClassResidualCount μ A
  let ν (j : ℕ) := zeroClassSampleLaw μ A (S j) (N j)
  let weights (j : ℕ) := zeroClassSampleWeight μ A (S j) (N j)
  let R (j : ℕ) : Set (S j ⊕ Fin (N j)) := Set.range Sum.inr
  let : ∀ j v, IsProbabilityMeasure (ν j v) := fun j =>
    zeroClassSampleLaw_probability μ A (S j) (N j) hpos
      (zeroClassResidualCount_nonzero_imp μ A j)
  have hw (j : ℕ) : Palette.IsProbabilityWeight (weights j) :=
    zeroClassSampleWeight_probability μ A hA hdisj (S j) (N j) (hS j)
      (zeroClassResidualCount_eq_zero_imp μ A j)
  have hz (j : ℕ) (f : Fin (n+3) → S j ⊕ Fin (N j)) (a b : Fin (n+3))
      (hab : a ≠ b) (hf : f a = f b) (hout : f a ∉ R j) :
      W.averagedEdgeValue (ν j) f = 0 := by
    cases hfa : f a with
    | inl i =>
        exact W.averagedEdgeValue_zero_of_repeated_class μ A hA hzero
          (S j) (N j) f i a b hab hfa (hf.symm.trans hfa)
    | inr r => exact (hout ⟨r, hfa.symm⟩).elim
  have hsmall (j : ℕ) (v : S j ⊕ Fin (N j)) (hv : v ∈ R j) :
      weights j v ≤ zeroClassResidualWeight μ A S j := by
    obtain ⟨r, rfl⟩ := hv
    exact le_rfl
  exact W.tendsto_integral_weightedValue_sample_of_residual_error
    (fun j => S j ⊕ Fin (N j)) weights hw ν R hz
    (zeroClassResidualWeight μ A S) (zeroClassResidualWeight_nonneg μ A S) hsmall
    (tendsto_zeroClassResidualWeight μ A S hmass)
    (W.tendsto_zeroClass_mixture_edgeDensity μ A hA hdisj S hS hmass)

/-- For an actual extremal forbidden-family kernel, the transversal score
converges in `L¹`, with no independence or variance assertion between orders. -/
theorem tendsto_zeroClassSample_L1 {ι : Type w} {C : ι → Type z} [Countable ι]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (W : Hypergraphon (n+3) Ω) (F : ∀ i, KGraph (n+3) (C i))
    (hFedge : ∀ i, (F i).edges.Nonempty)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : ∀ i, W.homDensity μ (F i) = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density F)
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (S : ℕ → Finset J) (hS : ∀ j, 0 < μ.real (zeroClassTruncation A (S j)))
    (hmass : Tendsto (fun j => μ.real (zeroClassTruncation A (S j))) atTop (𝓝 1)) :
    Tendsto (fun j => ∫ x,
      |W.zeroClassSampleScore μ A (S j) (zeroClassResidualCount μ A j) x - W.edgeDensity μ|
      ∂sampleMeasureWith (zeroClassSampleLaw μ A (S j) (zeroClassResidualCount μ A j)))
      atTop (𝓝 0) := by
  let N := zeroClassResidualCount μ A
  let ν (j : ℕ) := zeroClassSampleLaw μ A (S j) (N j)
  let weights (j : ℕ) := zeroClassSampleWeight μ A (S j) (N j)
  let : ∀ j v, IsProbabilityMeasure (ν j v) := fun j =>
    zeroClassSampleLaw_probability μ A (S j) (N j) hpos
      (zeroClassResidualCount_nonzero_imp μ A j)
  apply Sampling.tendsto_integral_abs_sub_of_ae_le
    (fun j => SampleSpace (n+3) (S j ⊕ Fin (N j)) Ω)
    (fun j => sampleMeasureWith (ν j)) (fun j => W.zeroClassSampleScore μ A (S j) (N j))
  · exact fun j => W.integrable_weightedValue_sample_with (weights j) (ν j)
  · intro j
    rw [hext]
    exact W.ae_weightedValue_sample_le_density F hFedge μ hF (ν j)
      (zeroClassSampleLaw_absolutelyContinuous μ A (S j) (N j)) (weights j)
      (zeroClassSampleWeight_probability μ A hA hdisj (S j) (N j) (hS j)
        (zeroClassResidualCount_eq_zero_imp μ A j))
  · exact W.tendsto_zeroClassSample_firstMoment μ A hA hpos hdisj hzero S hS hmass

end SingletonTransfer.Structure.Hypergraphon
