module

public import SingletonTransfer.Structure.SamplingDisjointKernel
public import SingletonTransfer.Structure.SamplingFirstMoment

/-!
# Second moments and simultaneous approximation by genuine finite samples

Two disjoint source copies identify the exact finite square. Their actual
kernel density factors by independence, so the first-moment theorem yields
vanishing mean squared error. A finite sum of these errors selects one actual
sample satisfying any almost-sure side condition and all requested tests.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Filter
open scoped Topology BigOperators

universe u
variable {k n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

theorem integrable_finiteHomDensity_sample_sq (W : Hypergraphon k Ω) (A : FiniteGraph k)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n) :
    Integrable (fun x : SampleSpace k (Fin n) Ω => (finiteHomDensity A (W.sampleGraph x))^2)
      (sampleMeasure μ) := by
  apply integrable_of_range_unit ((W.measurable_finiteHomDensity_sample A).pow_const 2)
  intro x
  have h := finiteHomDensity_mem_Icc A (W.sampleGraph x) hn
  refine ⟨sq_nonneg _, ?_⟩
  simpa only [pow_two, mul_one] using mul_self_le_mul_self h.1 h.2

/-- The second moment converges to the square of the actual kernel coordinate. -/
theorem tendsto_integral_finiteHomDensity_sample_sq (hk : 0 < k) (W : Hypergraphon k Ω)
    (A : FiniteGraph k) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => ∫ x : SampleSpace k (Fin (N j)) Ω,
      (finiteHomDensity A (W.sampleGraph x))^2 ∂sampleMeasure μ)
      atTop (𝓝 ((W.homDensity μ A.2)^2)) := by
  have h := W.tendsto_integral_finiteHomDensity_sample (disjointTest A A) μ N hN
  rw [homDensity_disjointTest hk, ← pow_two] at h
  apply h.congr'
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change finiteHomDensity (disjointTest A A) (W.sampleGraph x) =
      (finiteHomDensity A (W.sampleGraph x))^2
    simpa only [pow_two] using finiteHomDensity_disjointTest A A (W.sampleGraph x) (by omega)

theorem integrable_finiteHomDensity_sample_error_sq (W : Hypergraphon k Ω)
    (A : FiniteGraph k) (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n) :
    Integrable (fun x : SampleSpace k (Fin n) Ω =>
      (finiteHomDensity A (W.sampleGraph x) - W.homDensity μ A.2)^2) (sampleMeasure μ) := by
  apply integrable_of_range_unit
    (((W.measurable_finiteHomDensity_sample A).sub measurable_const).pow_const 2)
  intro x
  have h := finiteHomDensity_mem_Icc A (W.sampleGraph x) hn
  have ht0 := W.homDensity_nonneg μ A.2
  have ht1 := W.homDensity_le_one μ A.2
  have hd : |finiteHomDensity A (W.sampleGraph x) - W.homDensity μ A.2| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [h.1, ht1], by linarith only [h.2, ht0]⟩
  refine ⟨sq_nonneg _, ?_⟩
  have hh := mul_self_le_mul_self (abs_nonneg _) hd
  change (finiteHomDensity A (W.sampleGraph x) - W.homDensity μ A.2)^2 ≤ 1
  simpa only [← pow_two, sq_abs, one_pow] using hh

theorem integral_finiteHomDensity_sample_error_sq (W : Hypergraphon k Ω)
    (A : FiniteGraph k) (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n) :
    (∫ x : SampleSpace k (Fin n) Ω,
      (finiteHomDensity A (W.sampleGraph x) - W.homDensity μ A.2)^2 ∂sampleMeasure μ) =
      (∫ x : SampleSpace k (Fin n) Ω, (finiteHomDensity A (W.sampleGraph x))^2 ∂sampleMeasure μ) -
      2 * W.homDensity μ A.2 * (∫ x : SampleSpace k (Fin n) Ω,
        finiteHomDensity A (W.sampleGraph x) ∂sampleMeasure μ) + (W.homDensity μ A.2)^2 := by
  let f : SampleSpace k (Fin n) Ω → ℝ := fun x => finiteHomDensity A (W.sampleGraph x)
  let p := W.homDensity μ A.2
  change (∫ x, (f x - p)^2 ∂sampleMeasure μ) =
    (∫ x, (f x)^2 ∂sampleMeasure μ) - 2*p*(∫ x, f x ∂sampleMeasure μ) + p^2
  have hi : Integrable f (sampleMeasure μ) := W.integrable_finiteHomDensity_sample A μ
  have hs : Integrable (fun x => (f x)^2) (sampleMeasure μ) :=
    W.integrable_finiteHomDensity_sample_sq A μ hn
  have his : Integrable (fun x => (f x)^2 - (2*p)*f x) (sampleMeasure μ) :=
    hs.sub (hi.const_mul (2*p))
  have he (x : SampleSpace k (Fin n) Ω) : (f x-p)^2 = (f x)^2 - (2*p)*f x+p^2 := by ring
  simp_rw [he]
  rw [integral_add his (integrable_const (p^2)),
    integral_sub hs (hi.const_mul (2*p)), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]

/-- Genuine finite homomorphism densities concentrate in mean square. -/
theorem tendsto_integral_finiteHomDensity_sample_error_sq (hk : 0 < k)
    (W : Hypergraphon k Ω) (A : FiniteGraph k) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => ∫ x : SampleSpace k (Fin (N j)) Ω,
      (finiteHomDensity A (W.sampleGraph x) - W.homDensity μ A.2)^2 ∂sampleMeasure μ)
      atTop (𝓝 0) := by
  have h := ((W.tendsto_integral_finiteHomDensity_sample_sq hk A μ N hN).sub
    ((W.tendsto_integral_finiteHomDensity_sample A μ N hN).const_mul
      (2 * W.homDensity μ A.2))).add_const ((W.homDensity μ A.2)^2)
  have he : (W.homDensity μ A.2)^2 -
      2 * W.homDensity μ A.2 * W.homDensity μ A.2 + (W.homDensity μ A.2)^2 = 0 := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
  exact (W.integral_finiteHomDensity_sample_error_sq A μ (by omega)).symm

/-- At arbitrarily large orders one actual sample simultaneously approximates
any finite list of tests and satisfies the supplied almost-sure property. -/
theorem exists_sample_approximating_finite_tests (hk : 0 < k) (W : Hypergraphon k Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (tests : Finset (FiniteGraph k))
    {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ)
    (P : (n : ℕ) → SampleSpace k (Fin n) Ω → Prop)
    (hP : ∀ n, ∀ᵐ x ∂sampleMeasure μ, P n x) :
    ∃ n, N₀ ≤ n ∧ 0 < n ∧ ∃ x : SampleSpace k (Fin n) Ω,
      P n x ∧ ∀ A ∈ tests, |finiteHomDensity A (W.sampleGraph x) - W.homDensity μ A.2| < ε := by
  have hlim : Tendsto (fun n : ℕ => ∑ A ∈ tests, ∫ x : SampleSpace k (Fin n) Ω,
      (finiteHomDensity A (W.sampleGraph x) - W.homDensity μ A.2)^2 ∂sampleMeasure μ)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum tests
      (fun A _ => W.tendsto_integral_finiteHomDensity_sample_error_sq hk A μ (fun j => j) tendsto_id)
  obtain ⟨n, hnmean, hnlarge⟩ := ((hlim.eventually
    (eventually_lt_nhds (sq_pos_of_pos hε))).and (eventually_ge_atTop (max N₀ 1))).exists
  have hn : 0 < n := by omega
  let cost : SampleSpace k (Fin n) Ω → ℝ := fun x =>
    ∑ A ∈ tests, (finiteHomDensity A (W.sampleGraph x) - W.homDensity μ A.2)^2
  have hi : Integrable cost (sampleMeasure μ) := integrable_finsetSum tests
    (fun A _ => W.integrable_finiteHomDensity_sample_error_sq A μ hn)
  have hc : (∫ x, cost x ∂sampleMeasure μ) < ε^2 := by
    rw [show (∫ x, cost x ∂sampleMeasure μ) = ∑ A ∈ tests,
      ∫ x : SampleSpace k (Fin n) Ω,
        (finiteHomDensity A (W.sampleGraph x) - W.homDensity μ A.2)^2 ∂sampleMeasure μ from
      integral_finsetSum tests (fun A _ => W.integrable_finiteHomDensity_sample_error_sq A μ hn)]
    exact hnmean
  have hex : ∃ x, P n x ∧ cost x < ε^2 := by
    by_contra h
    push Not at h
    have hle := integral_mono_ae (integrable_const (ε^2)) hi
      ((hP n).mono (fun x hx => h x hx))
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact (not_le_of_gt hc) hle
  obtain ⟨x, hxP, hx⟩ := hex
  refine ⟨n, by omega, hn, x, hxP, ?_⟩
  intro A hA
  apply abs_lt_of_sq_lt_sq _ hε.le
  exact (Finset.single_le_sum (fun B _ => sq_nonneg
    (finiteHomDensity B (W.sampleGraph x) - W.homDensity μ B.2)) hA).trans_lt hx

end SingletonTransfer.Structure.Hypergraphon
