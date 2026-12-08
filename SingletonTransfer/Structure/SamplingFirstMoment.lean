module

public import SingletonTransfer.Structure.SamplingKernelMeasure
public import SingletonTransfer.Structure.HomProfiles
public import SingletonTransfer.Weighted.DenseSamples
public import SingletonTransfer.Weighted.LawMixture
public import SingletonTransfer.Weighted.FiniteMeanInstances
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The first moment of a genuine hypergraphon sample

The injective label maps have exactly the kernel homomorphism probability.
All other maps have total weight at most the birthday bound. This proves the
first-moment convergence on arbitrary probability spaces, including atoms.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling WeightedKernel Filter Set
open scoped ENNReal BigOperators Topology

universe u
variable {k n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

/-- Finite homomorphism density is the uniform average of the individual
map indicators in the actual random sample. -/
theorem finiteHomDensity_sample_eq_mean (W : Hypergraphon k Ω) (A : FiniteGraph k)
    (x : SampleSpace k (Fin n) Ω) :
    finiteHomDensity A (W.sampleGraph x) =
      mean (piWeight fun _ : Fin A.1 => uniformFinWeight n)
        (fun f => W.homMapIndicator A.2 f x) := by
  rw [finiteHomDensity, Palette.homDensity_eq_mean]
  simp_rw [homMapIndicator_eq_palette_indicator]
  exact mean_instances _ _ _ _

theorem measurable_finiteHomDensity_sample (W : Hypergraphon k Ω) (A : FiniteGraph k) :
    Measurable (fun x : SampleSpace k (Fin n) Ω => finiteHomDensity A (W.sampleGraph x)) := by
  simp_rw [finiteHomDensity_sample_eq_mean, mean]
  exact Finset.measurable_sum _ (fun f _ => measurable_const.mul
    (W.measurable_homMapIndicator A.2 f))

theorem integrable_finiteHomDensity_sample (W : Hypergraphon k Ω) (A : FiniteGraph k)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Integrable (fun x : SampleSpace k (Fin n) Ω => finiteHomDensity A (W.sampleGraph x))
      (sampleMeasure μ) := by
  simp_rw [finiteHomDensity_sample_eq_mean, mean]
  exact integrable_finsetSum _ (fun f _ => (W.integrable_homMapIndicator A.2 f μ).const_mul _)

theorem integral_finiteHomDensity_sample_eq_mean (W : Hypergraphon k Ω) (A : FiniteGraph k)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫ x : SampleSpace k (Fin n) Ω, finiteHomDensity A (W.sampleGraph x) ∂sampleMeasure μ) =
      mean (piWeight fun _ : Fin A.1 => uniformFinWeight n)
        (fun f => ∫ x, W.homMapIndicator A.2 f x ∂sampleMeasure μ) := by
  simp_rw [finiteHomDensity_sample_eq_mean, mean]
  rw [integral_finsetSum _ (fun f _ => (W.integrable_homMapIndicator A.2 f μ).const_mul _)]
  simp_rw [integral_const_mul]

theorem integral_homMapIndicator_range (W : Hypergraphon k Ω) (A : FiniteGraph k)
    (f : Fin A.1 → Fin n) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    0 ≤ (∫ x, W.homMapIndicator A.2 f x ∂sampleMeasure μ) ∧
      (∫ x, W.homMapIndicator A.2 f x ∂sampleMeasure μ) ≤ 1 := by
  refine ⟨integral_nonneg (fun x => (W.homMapIndicator_range A.2 f x).1), ?_⟩
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono (W.integrable_homMapIndicator A.2 f μ) (integrable_const (1 : ℝ))
      (fun x => (W.homMapIndicator_range A.2 f x).2)

/-- The only error in the first moment comes from colliding vertex labels. -/
theorem abs_integral_finiteHomDensity_sample_sub_le (W : Hypergraphon k Ω)
    (A : FiniteGraph k) (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n) :
    |(∫ x : SampleSpace k (Fin n) Ω, finiteHomDensity A (W.sampleGraph x)
        ∂sampleMeasure μ) - W.homDensity μ A.2| ≤ (A.1.choose 2 : ℝ) / (n : ℝ) := by
  classical
  let w := piWeight fun _ : Fin A.1 => uniformFinWeight n
  let bad := Finset.univ.filter (fun f : Fin A.1 → Fin n => ¬Function.Injective f)
  let a : (Fin A.1 → Fin n) → ℝ :=
    fun f => ∫ x, W.homMapIndicator A.2 f x ∂sampleMeasure μ
  have hw : Palette.IsProbabilityWeight w :=
    isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformFinWeight hn)
  have hpoint (f : Fin A.1 → Fin n) : |a f - W.homDensity μ A.2| ≤ indicator bad f := by
    by_cases hf : Function.Injective f
    · have hgood : f ∉ bad := by simp [bad, hf]
      have heq : a f = W.homDensity μ A.2 :=
        W.integral_homMapIndicator_of_injective A.2 ⟨f, hf⟩ μ
      simp [heq, WeightedKernel.indicator, hgood]
    · have hbad : f ∈ bad := by simp [bad, hf]
      rw [WeightedKernel.indicator, ite_eq_left hbad]
      have ha := W.integral_homMapIndicator_range A f μ
      have ht0 := W.homDensity_nonneg μ A.2
      have ht1 := W.homDensity_le_one μ A.2
      change 0 ≤ a f ∧ a f ≤ 1 at ha
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [integral_finiteHomDensity_sample_eq_mean]
  change |mean w a - W.homDensity μ A.2| ≤ _
  calc
    |mean w a - W.homDensity μ A.2| =
        |mean w (fun f => a f - W.homDensity μ A.2)| := by
          rw [mean_sub, mean_const hw]
    _ ≤ mean w (fun f => |a f - W.homDensity μ A.2|) := abs_mean_le_mean_abs hw.1 _
    _ ≤ mean w (indicator bad) := mean_mono hw.1 hpoint
    _ = mass w bad := mean_indicator _ _
    _ ≤ (A.1.choose 2 : ℝ) / (n : ℝ) := mass_noninjective_uniform_samples_le A.1 n hn

/-- Expected finite homomorphism densities converge to the actual kernel
density whenever the number of sampled vertices tends to infinity. -/
theorem tendsto_integral_finiteHomDensity_sample (W : Hypergraphon k Ω)
    (A : FiniteGraph k) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => ∫ x : SampleSpace k (Fin (N j)) Ω,
      finiteHomDensity A (W.sampleGraph x) ∂sampleMeasure μ)
      atTop (𝓝 (W.homDensity μ A.2)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) _
    ((tendsto_const_div_atTop_nhds_zero_nat (A.1.choose 2 : ℝ)).comp hN)
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
  simpa only [Real.norm_eq_abs, Function.comp_apply] using
    W.abs_integral_finiteHomDensity_sample_sub_le A μ (show 0 < N j by omega)

end SingletonTransfer.Structure.Hypergraphon
