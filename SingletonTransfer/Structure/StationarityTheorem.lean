module

public import SingletonTransfer.Structure.StationarityPairTilt
public import SingletonTransfer.Structure.StationarityPairMoments
public import SingletonTransfer.Structure.StationarityPairConditionalTest
public import SingletonTransfer.Structure.StationarityPairVariance
public import SingletonTransfer.Structure.ZeroKernelExtremal

/-!
# Full stationarity of a genuine extremal hypergraphon

The only extremal assumptions are the actual forbidden homomorphism densities
and equality with the ordinary Turán density.  The proof realizes both signs
of each sampling-law change, proves their absolute continuity, and computes
their density polynomials.  No stationarity conclusion is assumed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory
open scoped unitInterval

universe u v
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {ι : Type v} [Countable ι]

/-- Every bounded symmetric mean-zero pair test has zero first variation. -/
theorem integral_conditionalPairDensity_mul_eq_zero_of_extremal
    (W : Hypergraphon (n+3) Ω) (F : ι → FiniteGraph (n+3))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hFedge : ∀ i, (F i).2.edges.Nonempty)
    (hF : ∀ i, W.homDensity μ (F i).2 = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (fun i => (F i).2))
    (a : Ω → Ω → I → ℝ)
    (ham : Measurable (fun p : (Ω × Ω) × I => a p.1.1 p.1.2 p.2))
    (hasym : ∀ x y u, a x y u = a y x u)
    (hab : ∀ x y u, ‖a x y u‖ ≤ 1)
    (hmean : ∀ x y, (∫ u : I, a x y u) = 0) :
    (∫ p : (Ω × Ω) × I,
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 * a p.1.1 p.1.2 p.2
      ∂(μ.prod μ).prod (volume : Measure I)) = 0 := by
  have hzero := W.sum_pairTilt_first_moments_eq_zero F μ hFedge hF hext a ham hasym hab hmean
  rw [W.sum_integral_pairFacePerturbation μ a hasym,
    W.integral_value_mul_conditionalPairTest μ a ham hab] at hzero
  have hc : (0 : ℝ) < ((n+3).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n+3)
  exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hc)

/-- The conditional pair density is independent of the shared pair coordinate
almost everywhere, obtained from the genuine variance perturbation. -/
theorem conditionalPairDensity_eq_pairKernel_ae_of_extremal
    (W : Hypergraphon (n+3) Ω) (F : ι → FiniteGraph (n+3))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hFedge : ∀ i, (F i).2.edges.Nonempty)
    (hF : ∀ i, W.homDensity μ (F i).2 = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (fun i => (F i).2)) :
    ∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2 := by
  apply W.conditionalPairDensity_eq_pairKernel_ae_of_firstVariation_zero μ
  exact W.integral_conditionalPairDensity_mul_eq_zero_of_extremal F μ hFedge hF hext
    (W.pairDeviation μ) (W.measurable_pairDeviation μ) (W.pairDeviation_symm μ)
    (W.pairDeviation_norm_le_one μ) (W.integral_pairDeviation μ)

/-- Lemma 3.2, including all three conclusions, for any countable forbidden family.
Finite families and the paper's single forbidden graph are particular cases. -/
theorem lemma_3_2 (W : Hypergraphon (n+3) Ω)
    (F : ι → FiniteGraph (n+3)) (i₀ : ι)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hFedge : ∀ i, (F i).2.edges.Nonempty)
    (hF : ∀ i, W.homDensity μ (F i).2 = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (fun i => (F i).2)) :
    (∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2) ∧
    (∀ᵐ x ∂μ, W.rowDensity μ x = OrdinaryDensity.density (fun i => (F i).2)) ∧
    ZeroKernel.IntegralConditionallyNegative μ (W.pairKernel μ) := by
  have hv := W.vertex_stationarity_of_extremal F i₀ μ hFedge hF hext
  refine ⟨W.conditionalPairDensity_eq_pairKernel_ae_of_extremal F μ hFedge hF hext, ?_, hv.2⟩
  simpa only [hext] using hv.1

end SingletonTransfer.Structure.Hypergraphon
