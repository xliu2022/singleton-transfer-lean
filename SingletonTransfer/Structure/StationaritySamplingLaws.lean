module

public import SingletonTransfer.Structure.Hypergraphon
public import SingletonTransfer.Structure.SamplingAbsoluteContinuity
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Actual absolutely continuous changes of finite sampling laws -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Stationarity

open MeasureTheory ProbabilityTheory Set Function
open scoped BigOperators ENNReal

universe u v

/-- Product densities really are the Radon--Nikodym densities of independently tilted laws. -/
theorem pi_withDensity {J : Type u} [Fintype J] {Y : J → Type v}
    [∀ j, MeasurableSpace (Y j)] (μ : ∀ j, Measure (Y j)) [∀ j, IsProbabilityMeasure (μ j)]
    (f : ∀ j, Y j → ℝ≥0∞) (hf : ∀ j, Measurable (f j))
    [∀ j, SigmaFinite ((μ j).withDensity (f j))] :
    Measure.pi (fun j => (μ j).withDensity (f j)) =
      (Measure.pi μ).withDensity (fun x => ∏ j, f j (x j)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  have hset : MeasurableSet (Set.pi Set.univ s) :=
    MeasurableSet.pi (Set.to_countable _) (fun j _ => hs j)
  rw [withDensity_apply _ hset, ← lintegral_indicator hset]
  have hpoint (x : ∀ j, Y j) :
      (Set.pi Set.univ s).indicator (fun x => ∏ j, f j (x j)) x =
        ∏ j, (s j).indicator (f j) (x j) := by
    by_cases hx : x ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hx]
      apply Finset.prod_congr rfl
      intro j _
      exact (Set.indicator_of_mem (hx j (Set.mem_univ j)) _).symm
    · rw [Set.indicator_of_notMem hx]
      have hn : ¬ ∀ j, x j ∈ s j := by simpa only [Set.mem_univ_pi] using hx
      obtain ⟨j, hj⟩ := not_forall.mp hn
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
  simp_rw [hpoint]
  have hind := iIndepFun_pi (μ := μ) (fun j => ((hf j).indicator (hs j)).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun j (x : ∀ j, Y j) => (s j).indicator (f j) (x j)) hind
    (fun j => ((hf j).indicator (hs j)).comp (measurable_pi_apply j))]
  apply Finset.prod_congr rfl
  intro j _
  rw [(measurePreserving_eval μ j).lintegral_comp ((hf j).indicator (hs j)),
    lintegral_indicator (hs j), withDensity_apply _ (hs j)]

variable {X : Type*} [MeasurableSpace X]

/-- An actual linear change of the vertex law. -/
def linearTilt (μ : Measure X) (g : X → ℝ) (t : ℝ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (1 + t * g x))

theorem linearTilt_absolutelyContinuous (μ : Measure X) (g : X → ℝ) (t : ℝ) :
    linearTilt μ g t ≪ μ := withDensity_absolutelyContinuous _ _

/-- Mean zero and nonnegativity normalize the tilted law exactly. -/
theorem linearTilt_probability (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (hg : Integrable g μ) (hmean : (∫ x, g x ∂μ) = 0)
    (t : ℝ) (hnonneg : ∀ x, 0 ≤ 1 + t * g x) :
    IsProbabilityMeasure (linearTilt μ g t) := by
  have hint : Integrable (fun x => 1 + t * g x) μ :=
    (integrable_const 1).add (hg.const_mul t)
  constructor
  rw [linearTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ hnonneg), integral_add (integrable_const 1) (hg.const_mul t), integral_const_mul,
    hmean]
  simp

omit [MeasurableSpace X] in
/-- For a bounded perturbation, both signs are admissible in an explicit neighborhood. -/
theorem linearTilt_nonneg_of_abs_le {g : X → ℝ} {M t : ℝ}
    (hM : 0 < M) (hg : ∀ x, |g x| ≤ M) (ht : |t| ≤ 1 / M) :
    ∀ x, 0 ≤ 1 + t * g x := by
  intro x
  have hb : |t * g x| ≤ 1 := by
    rw [abs_mul]
    calc |t| * |g x| ≤ (1 / M) * M := mul_le_mul ht (hg x) (abs_nonneg _) (by positivity)
         _ = 1 := one_div_mul_cancel (ne_of_gt hM)
  linarith [(abs_le.mp hb).1]

/-- The integral under the changed law is exactly the multiplicative perturbation. -/
theorem integral_linearTilt (μ : Measure X) (g : X → ℝ) (hg : Measurable g)
    (t : ℝ) (hnonneg : ∀ x, 0 ≤ 1 + t * g x) (F : X → ℝ) :
    (∫ x, F x ∂linearTilt μ g t) = ∫ x, (1 + t * g x) * F x ∂μ := by
  rw [linearTilt, integral_withDensity_eq_integral_toReal_smul]
  · simp_rw [ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul]
  · fun_prop
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

end SingletonTransfer.Structure.Stationarity

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory

universe u v
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]

/-- Absolute continuity of the vertex law implies absolute continuity of every finite sample. -/
theorem coordinateMeasure_absolutelyContinuous (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ν ≪ μ) :
    coordinateMeasure (k := k) (V := V) ν ≪ coordinateMeasure (k := k) (V := V) μ :=
  (Sampling.absolutelyContinuous_pi (fun _ : V => ν) (fun _ : V => μ) (fun _ => h)).prod
    Measure.AbsolutelyContinuous.rfl

/-- Every vanishing homomorphism density remains zero after an absolutely continuous change
of the vertex law.  The graphon and all higher-coordinate dependence are unchanged. -/
theorem homDensity_zero_of_absolutelyContinuous (W : Hypergraphon k Ω) (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ν ≪ μ) (G : KGraph k V)
    (hzero : W.homDensity μ G = 0) : W.homDensity ν G = 0 := by
  have heq : W.homIntegrand G =ᵐ[coordinateMeasure μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (W.homIntegrand_nonneg G) (W.integrable_homIntegrand G μ)).mp hzero
  exact integral_eq_zero_of_ae
    (heq.filter_mono (coordinateMeasure_absolutelyContinuous μ ν h).ae_le)

end SingletonTransfer.Structure.Hypergraphon
