module

public import SingletonTransfer.Structure.ZeroKernelIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Extension of bounded conditional-negativity tests

Simple measurable approximations are centered by their actual means.
Dominated convergence proves the full integral inequality, first on `L¹`
and consequently on `L²` in a probability space.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Stationarity

open MeasureTheory Set Filter
open scoped ENNReal Topology

universe u
variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

local infixr:25 " →ₛ " => SimpleFunc

/-- Bounded measurable mean-zero tests suffice even for all integrable measurable tests. -/
theorem integral_nonpos_of_bounded_tests {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hK : ∀ x y, ‖K x y‖ ≤ 1)
    (hneg : ∀ g : X → ℝ, Measurable g → (∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) →
      (∫ x, g x ∂μ) = 0 → (∫ p : X × X, K p.1 p.2 * g p.1 * g p.2 ∂μ.prod μ) ≤ 0)
    (f : X → ℝ) (hfm : Measurable f) (hfi : Integrable f μ) (hmean : (∫ x, f x ∂μ) = 0) :
    (∫ p : X × X, K p.1 p.2 * f p.1 * f p.2 ∂μ.prod μ) ≤ 0 := by
  let a : ℕ → X →ₛ ℝ := fun n => SimpleFunc.approxOn f hfm Set.univ 0 (Set.mem_univ _) n
  let m : ℕ → ℝ := fun n => ∫ x, a n x ∂μ
  let g : ℕ → X →ₛ ℝ := fun n => a n - SimpleFunc.const X (m n)
  let B : ℝ := ∫ x, ‖f x‖ + ‖f x‖ ∂μ
  let D : X → ℝ := fun x => ‖f x‖ + ‖f x‖ + B
  have ha_bound (n : ℕ) (x : X) : ‖a n x‖ ≤ ‖f x‖ + ‖f x‖ :=
    SimpleFunc.norm_approxOn_zero_le hfm (Set.mem_univ _) x n
  have ha_lim (x : X) : Tendsto (fun n => a n x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn hfm (Set.mem_univ _) (by simp)
  have hm_lim : Tendsto m atTop (𝓝 0) := by
    rw [← hmean]
    exact tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ + ‖f x‖)
      (fun n => (a n).measurable.aestronglyMeasurable) (hfi.norm.add hfi.norm)
      (fun n => ae_of_all _ (ha_bound n)) (ae_of_all _ ha_lim)
  have hm_bound (n : ℕ) : ‖m n‖ ≤ B := by
    calc
      ‖m n‖ ≤ ∫ x, ‖a n x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ B := integral_mono (a n).integrable_of_isFiniteMeasure.norm
        (hfi.norm.add hfi.norm) (ha_bound n)
  have hB : 0 ≤ B := integral_nonneg fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hD (x : X) : 0 ≤ D x := add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hB
  have hg_bound (n : ℕ) (x : X) : ‖g n x‖ ≤ D x := by
    change ‖a n x - m n‖ ≤ _
    exact (norm_sub_le _ _).trans (add_le_add (ha_bound n x) (hm_bound n))
  have hg_lim (x : X) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    simpa [g] using
      (ha_lim x).sub hm_lim
  have hg_mean (n : ℕ) : (∫ x, g n x ∂μ) = 0 := by
    change (∫ x, a n x - m n ∂μ) = 0
    rw [integral_sub (a n).integrable_of_isFiniteMeasure (integrable_const _)]
    simp [m]
  have hg_neg (n : ℕ) :
      (∫ p : X × X, K p.1 p.2 * g n p.1 * g n p.2 ∂μ.prod μ) ≤ 0 :=
    hneg (g n) (g n).measurable (g n).exists_forall_norm_le (hg_mean n)
  have hDi : Integrable D μ := (hfi.norm.add hfi.norm).add (integrable_const _)
  have hlim : Tendsto
      (fun n => ∫ p : X × X, K p.1 p.2 * g n p.1 * g n p.2 ∂μ.prod μ)
      atTop (𝓝 (∫ p : X × X, K p.1 p.2 * f p.1 * f p.2 ∂μ.prod μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun p : X × X => D p.1 * D p.2)
    · intro n
      exact ((hKm.mul ((g n).measurable.comp measurable_fst)).mul
        ((g n).measurable.comp measurable_snd)).aestronglyMeasurable
    · exact hDi.mul_prod hDi
    · intro n
      exact ae_of_all _ fun p => by
        rw [norm_mul, norm_mul]
        have h₁ := mul_le_mul (hK p.1 p.2) (hg_bound n p.1) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        have h₂ := mul_le_mul h₁ (hg_bound n p.2) (norm_nonneg _)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1) (hD p.1))
        simpa only [one_mul] using h₂
    · exact ae_of_all _ fun p => (tendsto_const_nhds.mul (hg_lim p.1)).mul (hg_lim p.2)
  exact le_of_tendsto hlim (Eventually.of_forall hg_neg)

/-- The full paper's `L²` conditional-negativity statement follows from the bounded tests. -/
theorem integralConditionallyNegative_of_bounded_tests {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hK : ∀ x y, ‖K x y‖ ≤ 1)
    (hneg : ∀ g : X → ℝ, Measurable g → (∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) →
      (∫ x, g x ∂μ) = 0 → (∫ p : X × X, K p.1 p.2 * g p.1 * g p.2 ∂μ.prod μ) ≤ 0) :
    ZeroKernel.IntegralConditionallyNegative μ K := by
  intro f hf hmean
  let a := hf.aestronglyMeasurable
  let f' : X → ℝ := a.mk f
  have heq : f =ᵐ[μ] f' := a.ae_eq_mk
  have hfi : Integrable f μ := hf.integrable (by norm_num)
  have hmean' : (∫ x, f' x ∂μ) = 0 := (integral_congr_ae heq).symm.trans hmean
  have h' := integral_nonpos_of_bounded_tests hKm hK hneg f' a.stronglyMeasurable_mk.measurable
    (hfi.congr heq) hmean'
  have heqprod : (fun p : X × X => K p.1 p.2 * f p.1 * f p.2) =ᵐ[μ.prod μ]
      (fun p : X × X => K p.1 p.2 * f' p.1 * f' p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp heq,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp heq] with p hp hq
    simp only [Function.comp_apply] at hp hq
    rw [hp, hq]
  rwa [integral_congr_ae heqprod]

end SingletonTransfer.Structure.Stationarity
