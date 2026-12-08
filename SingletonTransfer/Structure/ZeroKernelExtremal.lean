module

public import SingletonTransfer.Structure.ZeroKernelDecomposition
public import SingletonTransfer.Structure.SamplingFreeKernel
public import SingletonTransfer.Structure.StationarityKernel
public import SingletonTransfer.Structure.HypergraphonKernelSymmetry

/-!
# Zero classes of a genuine extremal hypergraphon

This file closes the hypotheses between the actual sampling theorem, vertex-law
stationarity, and the measurable zero-class decomposition. Its premises are
only the vanishing forbidden densities and equality with the ordinary Turán
density. Neither stationarity nor conditional negativity is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Filter Set

universe u v
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {ι : Type v} [Countable ι]

/-- The row and full `L²` conclusions of Lemma 3.2 from actual finite-family
extremality. The chosen family member only supplies the common zero test for
the variation theorem; all forbidden densities are preserved by absolute continuity. -/
theorem vertex_stationarity_of_extremal (W : Hypergraphon (n+2) Ω)
    (F : ι → FiniteGraph (n+2)) (i₀ : ι)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hFedge : ∀ i, (F i).2.edges.Nonempty)
    (hF : ∀ i, W.homDensity μ (F i).2 = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (fun i => (F i).2)) :
    (∀ᵐ x ∂μ, W.rowDensity μ x = W.edgeDensity μ) ∧
      ZeroKernel.IntegralConditionallyNegative μ (W.pairKernel μ) := by
  apply W.vertex_stationarity μ (F i₀).2 (hF i₀)
  intro ν hν hac _
  let _ := hν
  rw [hext]
  exact W.edgeDensity_le_ordinaryDensity F ν hFedge
    (fun i => W.homDensity_zero_of_absolutelyContinuous μ ν hac (F i).2 (hF i))

set_option maxHeartbeats 800000 in
/-- Lemma 3.3 for an actual extremal hypergraphon, including the vanishing of
the original edge kernel on every pair inside one of its zero classes. -/
theorem zero_class_decomposition_of_extremal (W : Hypergraphon (n+2) Ω)
    (F : ι → FiniteGraph (n+2)) (i₀ : ι)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hFedge : ∀ i, (F i).2.edges.Nonempty)
    (hF : ∀ i, W.homDensity μ (F i).2 = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (fun i => (F i).2)) :
    ∃ (J : Type u) (_ : Countable J) (A : J → Set Ω),
      (∀ j, MeasurableSet (A j) ∧ 0 < μ (A j)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, W.pairKernel μ x y = 0 ↔ ∃ j, x ∈ A j ∧ y ∈ A j) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂pairCompletionMeasure μ,
        (∃ j, x ∈ A j ∧ y ∈ A j) → W.value (pairCoordinates x y z) = 0) := by
  apply ZeroKernel.zero_class_decomposition_and_vanishing
    (W := fun p : (Ω × Ω) × PairCompletion n Ω =>
      W.value (pairCoordinates p.1.1 p.1.2 p.2))
    (ν := pairCompletionMeasure μ)
    (K := W.pairKernel μ)
    (W.measurable_pairKernel μ)
    (W.vertex_stationarity_of_extremal F i₀ μ hFedge hF hext).2
    (W.pairKernel_symm μ)
    (fun x y => ⟨W.pairKernel_nonneg μ x y, W.pairKernel_le_one μ x y⟩)
  · exact integrable_of_range_unit (W.measurable_value.comp measurable_pairCoordinates)
      (fun _ => ⟨W.nonneg _, W.le_one _⟩)
  · exact Filter.Eventually.of_forall (fun _ => W.nonneg _)
  · exact Filter.Eventually.of_forall (fun _ => Filter.Eventually.of_forall (fun _ => rfl))

end SingletonTransfer.Structure.Hypergraphon
