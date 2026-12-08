module

public import SingletonTransfer.Structure.SamplingResidualError
public import SingletonTransfer.Structure.SamplingHomFreeWith

/-!
# From extremal first moments to `L¹` and high-probability conclusions

The deficit is nonnegative almost surely. Thus convergence of the first
moment is exactly `L¹` convergence to the extremal value; Markov's elementary
indicator bound makes every fixed lower-density failure event negligible.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Sampling

open MeasureTheory Filter Set
open scoped Topology

universe u
variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Below an almost-sure constant upper bound, the `L¹` error is its mean deficit. -/
theorem integral_abs_sub_of_ae_le {f : X → ℝ} {β : ℝ} (hi : Integrable f μ)
    (hbound : ∀ᵐ x ∂μ, f x ≤ β) :
    (∫ x, |f x - β| ∂μ) = β - ∫ x, f x ∂μ := by
  have he : (fun x => |f x - β|) =ᵐ[μ] (fun x => β - f x) := by
    filter_upwards [hbound] with x hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
  rw [integral_congr_ae he, integral_sub (integrable_const β) hi]
  simp only [integral_const, probReal_univ, one_smul]

/-- A fixed lower-density event is controlled by the actual expected deficit. -/
theorem measureReal_le_level_le_deficit {f : X → ℝ} {β a : ℝ}
    (hm : Measurable f) (hi : Integrable f μ) (hbound : ∀ᵐ x ∂μ, f x ≤ β) (ha : a < β) :
    μ.real {x | f x ≤ a} ≤ (β - ∫ x, f x ∂μ) / (β - a) := by
  let B : Set X := {x | f x ≤ a}
  have hB : MeasurableSet B := measurableSet_le hm measurable_const
  have hcost : Integrable (fun x => (β-a) * B.indicator (fun _ => (1 : ℝ)) x) μ :=
    ((integrable_const (1 : ℝ)).indicator hB).const_mul (β-a)
  have hpoint : ∀ᵐ x ∂μ, (β-a) * B.indicator (fun _ => (1 : ℝ)) x ≤ β - f x := by
    filter_upwards [hbound] with x hx
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB, mul_one]
      exact sub_le_sub_left hxB β
    · rw [Set.indicator_of_notMem hxB, mul_zero]
      exact sub_nonneg.mpr hx
  have hle := integral_mono_ae hcost ((integrable_const β).sub hi) hpoint
  rw [integral_const_mul, integral_indicator hB, setIntegral_const] at hle
  change (β-a) * (μ.real B • (1 : ℝ)) ≤ ∫ x, β - f x ∂μ at hle
  rw [integral_sub (integrable_const β) hi] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at hle
  apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
  simpa only [mul_comm] using hle

variable (Xn : ℕ → Type u) [∀ n, MeasurableSpace (Xn n)]
    (μn : ∀ n, Measure (Xn n)) [∀ n, IsProbabilityMeasure (μn n)]
    (f : ∀ n, Xn n → ℝ)

/-- The sample spaces and laws may vary with the sample order. -/
theorem tendsto_integral_abs_sub_of_ae_le {β : ℝ}
    (hi : ∀ n, Integrable (f n) (μn n))
    (hbound : ∀ n, ∀ᵐ x ∂μn n, f n x ≤ β)
    (hmean : Tendsto (fun n => ∫ x, f n x ∂μn n) atTop (𝓝 β)) :
    Tendsto (fun n => ∫ x, |f n x - β| ∂μn n) atTop (𝓝 0) := by
  simp_rw [integral_abs_sub_of_ae_le (hi _) (hbound _)]
  simpa only [sub_self] using (tendsto_const_nhds (x := β)).sub hmean

theorem tendsto_measureReal_le_level_zero {β a : ℝ}
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) (μn n))
    (hbound : ∀ n, ∀ᵐ x ∂μn n, f n x ≤ β)
    (hmean : Tendsto (fun n => ∫ x, f n x ∂μn n) atTop (𝓝 β)) (ha : a < β) :
    Tendsto (fun n => (μn n).real {x | f n x ≤ a}) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun n =>
    measureReal_le_level_le_deficit (hm n) (hi n) (hbound n) ha)
  have hlim := ((tendsto_const_nhds (x := β)).sub hmean).div_const (β-a)
  simpa only [sub_self, zero_div] using hlim

/-- Any failure event that can only happen below the fixed density threshold
has probability tending to zero, even if its measurability is not needed. -/
theorem tendsto_measureReal_failure_zero {β a : ℝ}
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) (μn n))
    (hbound : ∀ n, ∀ᵐ x ∂μn n, f n x ≤ β)
    (hmean : Tendsto (fun n => ∫ x, f n x ∂μn n) atTop (𝓝 β)) (ha : a < β)
    (Bad : ∀ n, Set (Xn n)) (hBad : ∀ n, ∀ᵐ x ∂μn n, x ∈ Bad n → f n x ≤ a) :
    Tendsto (fun n => (μn n).real (Bad n)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg) _
    (tendsto_measureReal_le_level_zero Xn μn f hm hi hbound hmean ha)
  intro n
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hBad n))

/-- A measurable structural property forced above the threshold has
probability tending to one. -/
theorem tendsto_measureReal_success_one {β a : ℝ}
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) (μn n))
    (hbound : ∀ n, ∀ᵐ x ∂μn n, f n x ≤ β)
    (hmean : Tendsto (fun n => ∫ x, f n x ∂μn n) atTop (𝓝 β)) (ha : a < β)
    (Good : ∀ n, Set (Xn n)) (hGood : ∀ n, MeasurableSet (Good n))
    (hforce : ∀ n, ∀ᵐ x ∂μn n, a < f n x → x ∈ Good n) :
    Tendsto (fun n => (μn n).real (Good n)) atTop (𝓝 1) := by
  have hbad : ∀ n, ∀ᵐ x ∂μn n, x ∈ (Good n)ᶜ → f n x ≤ a := by
    intro n
    filter_upwards [hforce n] with x hx
    exact fun h => le_of_not_gt (fun hg => h (hx hg))
  have hlim := tendsto_measureReal_failure_zero Xn μn f hm hi hbound hmean ha
    (fun n => (Good n)ᶜ) hbad
  have heq (n : ℕ) : (μn n).real (Good n) = 1 - (μn n).real ((Good n)ᶜ) := by
    rw [measureReal_compl (hGood n), probReal_univ]
    ring
  simp_rw [heq]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim

end SingletonTransfer.Structure.Sampling
