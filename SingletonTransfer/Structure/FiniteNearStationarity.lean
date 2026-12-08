module

public import SingletonTransfer.Structure.FiniteGraphKernelAverages
public import SingletonTransfer.Structure.StationarityNearRows

/-!
# Actual near-extremal finite pair-degree matrices

Every quantity here is a finite sum on the original uniform vertex set.
The first and second variation tests and row variance are obtained from
actual freeness and near-extremality, without a representation premise
for any limiting profile.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open MeasureTheory Filter KGraph Hypergraphon
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

universe u v
variable {m : ℕ} {ι : Type u} {C : ι → Type v} [Countable ι]
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Uniform bounded perturbations may depend arbitrarily on each host.
The displayed matrix is precisely the original graph's normalized pair
degree, not a regularized or reweighted surrogate. -/
theorem finite_pairDegree_near_bounded_tests
    (F : ∀ i, KGraph (m+2) (C i)) (hFedge : ∀ i, (F i).edges.Nonempty)
    (N : ℕ → ℕ) (G : ∀ j, KGraph (m+2) (Fin (N j))) (hN : ∀ j, 0 < N j)
    (hfree : ∀ j, HomFreeFamily F (G j))
    (hnear : Tendsto (fun j => (G j).uniformValue) atTop
      (nhds (OrdinaryDensity.density F)))
    (g : ∀ j, Fin (N j) → ℝ) (hgb : ∀ j x, ‖g j x‖ ≤ 1)
    (hmean : ∀ j, ∑ x, g j x = 0) :
    Tendsto (fun j => (∑ x, ∑ y, (G j).normalizedPairDegree x y * g j x) /
      (N j : ℝ)^2) atTop (nhds 0) ∧
    Tendsto (fun j => max ((∑ x, ∑ y,
      (G j).normalizedPairDegree x y * g j x * g j y) / (N j : ℝ)^2) 0)
      atTop (nhds 0) := by
  let W : ∀ j, Hypergraphon (m+2) (Fin (N j)) :=
    fun j => (finiteGraphTemplate (G j) (hN j)).kernel
  let μ : ∀ j, Measure (Fin (N j)) :=
    fun j => (finiteGraphTemplate (G j) (hN j)).measure
  let inst (j : ℕ) : IsProbabilityMeasure (μ j) :=
    (finiteGraphTemplate (G j) (hN j)).measure_probability
  have hWfree j i : (W j).homDensity (μ j) (F i) = 0 :=
    finiteGraphTemplate_homDensity_zero (G j) (hN j) (F i) (hfree j i)
  have hWnear : Tendsto (fun j => (W j).edgeDensity (μ j)) atTop
      (nhds (OrdinaryDensity.density F)) := by
    exact hnear.congr (fun j => (finiteGraphTemplate_edgeDensity (G j) (hN j)).symm)
  have hgm j : Measurable (g j) := measurable_of_countable (g j)
  have hmean' j : (∫ x, g j x ∂μ j) = 0 := by
    exact (finiteGraphTemplate_integral (G j) (hN j) (g j)).trans
      (by rw [hmean j, zero_div])
  obtain ⟨hl, hq⟩ := pairKernel_near_bounded_tests F hFedge (fun j => Fin (N j))
    W μ hWfree hWnear g hgm hgb hmean'
  have hlin j : (∫ p : Fin (N j) × Fin (N j),
      (W j).pairKernel (μ j) p.1 p.2 * g j p.1 ∂(μ j).prod (μ j)) =
      (∑ x, ∑ y, (G j).normalizedPairDegree x y * g j x) / (N j : ℝ)^2 := by
    refine (finiteGraphTemplate_integral_prod (G j) (hN j)
      (fun p => (W j).pairKernel (μ j) p.1 p.2 * g j p.1)).trans ?_
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    exact congrArg (fun z : ℝ => z * g j x) (finiteGraphTemplate_pairKernel (G j) (hN j) x y)
  have hquad j : (∫ p : Fin (N j) × Fin (N j),
      (W j).pairKernel (μ j) p.1 p.2 * g j p.1 * g j p.2 ∂(μ j).prod (μ j)) =
      (∑ x, ∑ y, (G j).normalizedPairDegree x y * g j x * g j y) / (N j : ℝ)^2 := by
    refine (finiteGraphTemplate_integral_prod (G j) (hN j)
      (fun p => (W j).pairKernel (μ j) p.1 p.2 * g j p.1 * g j p.2)).trans ?_
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    exact congrArg (fun z : ℝ => z * g j x * g j y)
      (finiteGraphTemplate_pairKernel (G j) (hN j) x y)
  exact ⟨hl.congr hlin, hq.congr (fun j => congrArg (fun z : ℝ => max z 0) (hquad j))⟩

/-- Near-extremality makes the actual row averages asymptotically
constant in mean square under the original uniform vertex law. -/
theorem finite_pairDegree_row_variance_tendsto_zero
    (F : ∀ i, KGraph (m+2) (C i)) (hFedge : ∀ i, (F i).edges.Nonempty)
    (N : ℕ → ℕ) (G : ∀ j, KGraph (m+2) (Fin (N j))) (hN : ∀ j, 0 < N j)
    (hfree : ∀ j, HomFreeFamily F (G j))
    (hnear : Tendsto (fun j => (G j).uniformValue) atTop
      (nhds (OrdinaryDensity.density F))) :
    Tendsto (fun j => (∑ x, ((∑ y, (G j).normalizedPairDegree x y) / (N j : ℝ) -
      (G j).uniformValue)^2) / (N j : ℝ)) atTop (nhds 0) := by
  let W : ∀ j, Hypergraphon (m+2) (Fin (N j)) :=
    fun j => (finiteGraphTemplate (G j) (hN j)).kernel
  let μ : ∀ j, Measure (Fin (N j)) :=
    fun j => (finiteGraphTemplate (G j) (hN j)).measure
  let inst (j : ℕ) : IsProbabilityMeasure (μ j) :=
    (finiteGraphTemplate (G j) (hN j)).measure_probability
  have hWfree j i : (W j).homDensity (μ j) (F i) = 0 :=
    finiteGraphTemplate_homDensity_zero (G j) (hN j) (F i) (hfree j i)
  have hWnear : Tendsto (fun j => (W j).edgeDensity (μ j)) atTop
      (nhds (OrdinaryDensity.density F)) :=
    hnear.congr (fun j => (finiteGraphTemplate_edgeDensity (G j) (hN j)).symm)
  have ht := tendsto_rowDensity_variance_of_near_extremal F hFedge
    (fun j => Fin (N j)) W μ hWfree hWnear
  apply ht.congr
  intro j
  refine (finiteGraphTemplate_integral (G j) (hN j)
    (fun x => ((W j).rowDensity (μ j) x - (W j).edgeDensity (μ j))^2)).trans ?_
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have hrow := finiteGraphTemplate_rowDensity (G j) (hN j) x
  have hed := finiteGraphTemplate_edgeDensity (G j) (hN j)
  exact congrArg (fun z : ℝ => z^2) (congrArg₂ (fun a b : ℝ => a-b) hrow hed)

end SingletonTransfer.Structure
