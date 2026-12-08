module

public import SingletonTransfer.Structure.StationaritySamplingLaws
public import SingletonTransfer.Structure.StationarityVariations

/-! # Vertex-law variations preserve freeness and have the actual product expansion -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Stationarity
open scoped BigOperators ENNReal Topology unitInterval

universe u v
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]

/-- Changing the iid vertex law multiplies the finite-coordinate density by exactly one
factor per vertex, with every proper-face law retained. -/
theorem coordinateMeasure_withDensity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ≥0∞) (hf : Measurable f) [IsProbabilityMeasure (μ.withDensity f)] :
    coordinateMeasure (k := k) (V := V) (μ.withDensity f) =
      (coordinateMeasure (k := k) (V := V) μ).withDensity (fun x => ∏ i, f (x.1 i)) := by
  unfold coordinateMeasure
  rw [Stationarity.pi_withDensity (fun _ : V => μ) (fun _ => f) (fun _ => hf)]
  exact prod_withDensity_left (show Measurable (fun x : V → Ω => ∏ i, f (x i)) from by fun_prop)

/-- Exact vertex-tilt formula for the actual edge integral. -/
theorem edgeDensity_linearTilt (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℝ) (hg : Measurable g) (t : ℝ) (hnonneg : ∀ x, 0 ≤ 1 + t * g x)
    [IsProbabilityMeasure (linearTilt μ g t)] :
    W.edgeDensity (linearTilt μ g t) =
      tiltedExpectation (coordinateMeasure μ) W.value
        (fun i : Fin k => fun x => g (x.1 i)) t := by
  let _ : IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (1 + t * g x))) :=
    inferInstanceAs (IsProbabilityMeasure (linearTilt μ g t))
  unfold edgeDensity linearTilt
  have hmeasure := coordinateMeasure_withDensity (k := k) (V := Fin k) μ
    (fun x => ENNReal.ofReal (1 + t * g x)) (by fun_prop)
  rw [hmeasure, integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_prod, ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul,
      tiltedExpectation]
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  · fun_prop
  · exact ae_of_all _ fun _ => ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)

/-- Global extremality among free kernels implies a genuine two-sided local maximum along
any bounded mean-zero change of vertex law. -/
theorem vertexTilt_isLocalMax (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : KGraph k V) (hfree : W.homDensity μ H = 0)
    (hmax : ∀ ν : Measure Ω, IsProbabilityMeasure ν → ν ≪ μ →
      W.homDensity ν H = 0 → W.edgeDensity ν ≤ W.edgeDensity μ)
    (g : Ω → ℝ) (hgm : Measurable g) (hgi : Integrable g μ)
    (hmean : (∫ x, g x ∂μ) = 0) {M : ℝ} (hM : 0 < M) (hgb : ∀ x, |g x| ≤ M) :
    IsLocalMax (tiltedExpectation (coordinateMeasure μ) W.value
      (fun i : Fin k => fun x => g (x.1 i))) 0 := by
  have hnb : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 / M := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by positivity : 0 < 1 / M)] with t ht
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using ht
  filter_upwards [hnb] with t ht
  have hnonneg := linearTilt_nonneg_of_abs_le hM hgb ht
  let := linearTilt_probability μ g hgi hmean t hnonneg
  have hac := linearTilt_absolutelyContinuous μ g t
  have hf := W.homDensity_zero_of_absolutelyContinuous μ (linearTilt μ g t) hac H hfree
  have hb := hmax (linearTilt μ g t) inferInstance hac hf
  rw [W.edgeDensity_linearTilt μ g hgm t hnonneg] at hb
  simpa [tiltedExpectation, edgeDensity] using hb

/-- Both actual moment constraints used in the vertex part of Lemma 3.2. -/
theorem vertexTilt_stationarity (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : KGraph k V) (hfree : W.homDensity μ H = 0)
    (hmax : ∀ ν : Measure Ω, IsProbabilityMeasure ν → ν ≪ μ →
      W.homDensity ν H = 0 → W.edgeDensity ν ≤ W.edgeDensity μ)
    (g : Ω → ℝ) (hgm : Measurable g) (hgi : Integrable g μ)
    (hmean : (∫ x, g x ∂μ) = 0) {M : ℝ} (hM : 0 < M) (hgb : ∀ x, |g x| ≤ M) :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card = 1),
      ∫ x, W.value x * ∏ i ∈ S, g (x.1 i) ∂coordinateMeasure μ) = 0 ∧
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card = 2),
      ∫ x, W.value x * ∏ i ∈ S, g (x.1 i) ∂coordinateMeasure μ) ≤ 0 := by
  apply bounded_tiltedExpectation_stationarity (coordinateMeasure μ) W.value
    (fun i : Fin k => fun x => g (x.1 i)) W.measurable_value
    (fun _ => hgm.comp ((measurable_pi_apply _).comp measurable_fst)) (C := 1) (M := M)
    (by positivity)
  · intro x
    simpa [abs_of_nonneg (W.nonneg x)] using W.le_one x
  · intro i x
    exact hgb _
  · exact W.vertexTilt_isLocalMax μ H hfree hmax g hgm hgi hmean hM hgb

end SingletonTransfer.Structure.Hypergraphon
