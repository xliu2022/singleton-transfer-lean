module

public import SingletonTransfer.Structure.StationarityPairPerturbation
public import SingletonTransfer.Structure.StationarityPairDensityFormula
public import SingletonTransfer.Structure.SamplingFreeKernel

/-! # Genuine two-sided pair-law variations at an extremal hypergraphon -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Stationarity
open scoped BigOperators Topology unitInterval

universe u v
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {ι : Type v} [Countable ι]

/-- Every bounded symmetric mean-zero pair perturbation has a genuine local maximum:
its realizations remain free and obey the actual sampling upper bound. -/
theorem pairTilt_isLocalMax_of_extremal (W : Hypergraphon k Ω)
    (F : ι → FiniteGraph k) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hFedge : ∀ i, (F i).2.edges.Nonempty)
    (hF : ∀ i, W.homDensity μ (F i).2 = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (fun i => (F i).2))
    (a : Ω → Ω → I → ℝ)
    (ham : Measurable (fun p : (Ω × Ω) × I => a p.1.1 p.1.2 p.2))
    (hasym : ∀ x y u, a x y u = a y x u)
    (hab : ∀ x y u, ‖a x y u‖ ≤ 1)
    (hmean : ∀ x y, (∫ u : I, a x y u) = 0) :
    IsLocalMax (tiltedExpectation (coordinateMeasure μ) W.value
      (fun s : AuxFace k (Fin k) => fun x => pairFacePerturbation a x.1 s (x.2 s))) 0 := by
  have hnb : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using ht
  filter_upwards [hnb] with t ht
  obtain ⟨T, hT⟩ := exists_pairTiltSampler a ham hasym hab hmean t ht
  have hAC (x y : Ω) : (volume : Measure I).map (T.value x y) ≪ volume := by
    rw [hT]
    exact linearTilt_absolutelyContinuous volume (a x y) t
  have hfree (i : ι) : (W.pairTransform T).homDensity μ (F i).2 = 0 :=
    W.homDensity_pairTransform_zero T μ hAC (F i).2 (hF i)
  have hb := (W.pairTransform T).edgeDensity_le_ordinaryDensity F μ hFedge hfree
  rw [← hext, W.edgeDensity_pairTransform_eq_tiltedExpectation T μ a ham hab t ht hT] at hb
  simpa [tiltedExpectation, edgeDensity] using hb

/-- The actual sum of first pair-face moments vanishes at extremality. -/
theorem sum_pairTilt_first_moments_eq_zero (W : Hypergraphon k Ω)
    (F : ι → FiniteGraph k) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hFedge : ∀ i, (F i).2.edges.Nonempty)
    (hF : ∀ i, W.homDensity μ (F i).2 = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (fun i => (F i).2))
    (a : Ω → Ω → I → ℝ)
    (ham : Measurable (fun p : (Ω × Ω) × I => a p.1.1 p.1.2 p.2))
    (hasym : ∀ x y u, a x y u = a y x u)
    (hab : ∀ x y u, ‖a x y u‖ ≤ 1)
    (hmean : ∀ x y, (∫ u : I, a x y u) = 0) :
    (∑ s : AuxFace k (Fin k), ∫ x : Coordinates k (Fin k) Ω,
      W.value x * pairFacePerturbation a x.1 s (x.2 s) ∂coordinateMeasure μ) = 0 := by
  classical
  have hm (s : AuxFace k (Fin k)) : Measurable (fun x : Coordinates k (Fin k) Ω =>
      pairFacePerturbation a x.1 s (x.2 s)) :=
    (measurable_pairFacePerturbation a ham s).comp
      (measurable_fst.prodMk ((measurable_pi_apply s).comp measurable_snd))
  have h := (bounded_tiltedExpectation_stationarity (coordinateMeasure μ) W.value
    (fun s : AuxFace k (Fin k) => fun x => pairFacePerturbation a x.1 s (x.2 s))
    W.measurable_value hm (C := 1) (M := 1) (by norm_num)
    (fun x => by simpa [abs_of_nonneg (W.nonneg x)] using W.le_one x)
    (fun s x => pairFacePerturbation_norm_le_one a hab x.1 s (x.2 s))
    (W.pairTilt_isLocalMax_of_extremal F μ hFedge hF hext a ham hasym hab hmean)).1
  rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter,
    Finset.powersetCard_one, Finset.sum_map] at h
  simpa only [Function.Embedding.coeFn_mk, Finset.prod_singleton] using h

end SingletonTransfer.Structure.Hypergraphon
