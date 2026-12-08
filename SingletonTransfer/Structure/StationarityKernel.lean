module

public import SingletonTransfer.Structure.StationarityVertexMoments
public import SingletonTransfer.Structure.StationarityClosure
public import SingletonTransfer.Structure.SamplingPositivity

/-! # Constant rows and conditional negativity of an extremal kernel -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Stationarity Filter
open scoped BigOperators

universe u v
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]

/-- The first two actual vertex-moment tests in terms of the conditional kernel. -/
theorem pairKernel_bounded_tests (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : KGraph (n+2) V) (hfree : W.homDensity μ H = 0)
    (hmax : ∀ ν : Measure Ω, IsProbabilityMeasure ν → ν ≪ μ →
      W.homDensity ν H = 0 → W.edgeDensity ν ≤ W.edgeDensity μ)
    (g : Ω → ℝ) (hgm : Measurable g) (hgb : ∃ M : ℝ, ∀ x, ‖g x‖ ≤ M)
    (hmean : (∫ x, g x ∂μ) = 0) :
    (∫ p : Ω × Ω, W.pairKernel μ p.1 p.2 * g p.1 ∂μ.prod μ) = 0 ∧
    (∫ p : Ω × Ω, W.pairKernel μ p.1 p.2 * g p.1 * g p.2 ∂μ.prod μ) ≤ 0 := by
  obtain ⟨M, hM⟩ := hgb
  have hgi : Integrable g μ := (integrable_const M).mono' hgm.aestronglyMeasurable (ae_of_all _ hM)
  have hbound : ∀ x, |g x| ≤ |M| + 1 := fun x =>
    (hM x).trans ((le_abs_self M).trans (by linarith))
  have hMom := W.vertexTilt_first_second_moments μ H hfree hmax g hgm hgi hmean
    (by positivity : 0 < |M| + 1) hbound
  have h01 : (0 : Fin (n+2)) ≠ 1 := Fin.zero_ne_one
  have hi (S : Finset (Fin (n+2))) :
      Integrable (fun x : Coordinates (n+2) (Fin (n+2)) Ω =>
        W.value x * ∏ i ∈ S, g (x.1 i)) (coordinateMeasure μ) :=
    integrable_mixedMoment_of_bounded (coordinateMeasure μ) W.value
      (fun i : Fin (n+2) => fun x => g (x.1 i)) W.measurable_value
      (fun i => hgm.comp ((measurable_pi_apply i).comp measurable_fst))
      (C := 1) (M := M) (by norm_num)
      (fun x => by simpa [abs_of_nonneg (W.nonneg x)] using W.le_one x) (fun _ x => hM _) S
  have hfirst := W.integral_value_mul_pairTest μ (fun p => g p.1) (by simpa using hi {0})
  have hsecond := W.integral_value_mul_pairTest μ (fun p => g p.1 * g p.2)
    (by simpa [h01] using hi {0, 1})
  constructor
  · exact hfirst.symm.trans hMom.1
  · have hm := hMom.2
    dsimp only at hsecond
    rw [hsecond] at hm
    simpa only [mul_assoc] using hm

/-- The complete `L²` inequality follows from the actual vertex-law variation and approximation. -/
theorem pairKernel_integralConditionallyNegative (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : KGraph (n+2) V) (hfree : W.homDensity μ H = 0)
    (hmax : ∀ ν : Measure Ω, IsProbabilityMeasure ν → ν ≪ μ →
      W.homDensity ν H = 0 → W.edgeDensity ν ≤ W.edgeDensity μ) :
    ZeroKernel.IntegralConditionallyNegative μ (W.pairKernel μ) := by
  apply integralConditionallyNegative_of_bounded_tests (W.measurable_pairKernel μ)
  · intro x y
    simpa only [Real.norm_eq_abs, abs_of_nonneg (W.pairKernel_nonneg μ x y)] using
      W.pairKernel_le_one μ x y
  · intro g hgm hgb hmean
    exact (W.pairKernel_bounded_tests μ H hfree hmax g hgm hgb hmean).2

/-- The actual row integral of the conditional pair kernel. -/
def rowDensity (W : Hypergraphon (n+2) Ω) (μ : Measure Ω) (x : Ω) : ℝ :=
  ∫ y, W.pairKernel μ x y ∂μ

@[fun_prop]
theorem measurable_rowDensity (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Measurable (W.rowDensity μ) :=
  (W.measurable_pairKernel μ).stronglyMeasurable.integral_prod_right.measurable

theorem rowDensity_range (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : Ω) : 0 ≤ W.rowDensity μ x ∧ W.rowDensity μ x ≤ 1 := by
  refine ⟨integral_nonneg (W.pairKernel_nonneg μ x), ?_⟩
  have hi : Integrable (fun y => W.pairKernel μ x y) μ := Sampling.integrable_of_range_unit
    ((W.measurable_pairKernel μ).comp measurable_prodMk_left)
    (fun y => ⟨W.pairKernel_nonneg μ x y, W.pairKernel_le_one μ x y⟩)
  have hb := integral_mono hi (integrable_const (1 : ℝ)) (W.pairKernel_le_one μ x)
  simpa [rowDensity] using hb

theorem integrable_pairKernel (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Integrable (Function.uncurry (W.pairKernel μ)) (μ.prod μ) :=
  Sampling.integrable_of_range_unit (W.measurable_pairKernel μ)
    (fun p => ⟨W.pairKernel_nonneg μ p.1 p.2, W.pairKernel_le_one μ p.1 p.2⟩)

theorem integral_rowDensity (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : (∫ x, W.rowDensity μ x ∂μ) = W.edgeDensity μ := by
  have he := integral_prod _ (W.integrable_pairKernel μ)
  exact he.symm.trans (W.integral_pairKernel μ)

/-- The row integral is constant almost everywhere; the constant is the actual edge density. -/
theorem rowDensity_eq_edgeDensity_ae (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : KGraph (n+2) V) (hfree : W.homDensity μ H = 0)
    (hmax : ∀ ν : Measure Ω, IsProbabilityMeasure ν → ν ≪ μ →
      W.homDensity ν H = 0 → W.edgeDensity ν ≤ W.edgeDensity μ) :
    ∀ᵐ x ∂μ, W.rowDensity μ x = W.edgeDensity μ := by
  let R : Ω → ℝ := W.rowDensity μ
  let b : ℝ := W.edgeDensity μ
  let g : Ω → ℝ := fun x => R x - b
  have hRi : Integrable R μ := Sampling.integrable_of_range_unit
    (W.measurable_rowDensity μ) (W.rowDensity_range μ)
  have hRmean : (∫ x, R x ∂μ) = b := W.integral_rowDensity μ
  have hb0 : 0 ≤ b := hRmean ▸ integral_nonneg (fun x => (W.rowDensity_range μ x).1)
  have hb1 : b ≤ 1 := by
    have hh := integral_mono hRi (integrable_const (1 : ℝ)) (fun x => (W.rowDensity_range μ x).2)
    simpa only [hRmean, integral_const, probReal_univ, one_smul] using hh
  have hgm : Measurable g := (W.measurable_rowDensity μ).sub measurable_const
  have hgi : Integrable g μ := hRi.sub (integrable_const _)
  have hgb (x : Ω) : ‖g x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    have hR := W.rowDensity_range μ x
    change |R x - b| ≤ 1
    apply abs_le.mpr
    dsimp [R] at *
    constructor <;> linarith
  have hgm0 : (∫ x, g x ∂μ) = 0 := by
    dsimp [g]
    rw [integral_sub hRi (integrable_const _), hRmean]
    simp
  have ht := (W.pairKernel_bounded_tests μ H hfree hmax g hgm ⟨1, hgb⟩ hgm0).1
  have hKt : Integrable (fun p : Ω × Ω => W.pairKernel μ p.1 p.2 * g p.1) (μ.prod μ) :=
    (W.integrable_pairKernel μ).mul_bdd (hgm.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => hgb p.1)
  rw [integral_prod _ hKt] at ht
  simp only [integral_mul_const] at ht
  change (∫ x, R x * g x ∂μ) = 0 at ht
  have hRg : Integrable (fun x => R x * g x) μ :=
    hRi.mul_bdd hgm.aestronglyMeasurable (ae_of_all _ hgb)
  have hsq : Integrable (fun x => (g x)^2) μ := by
    simpa only [pow_two] using hgi.mul_bdd hgm.aestronglyMeasurable (ae_of_all _ hgb)
  have hzero : (∫ x, (g x)^2 ∂μ) = 0 := by
    have he : (fun x => (g x)^2) = (fun x => R x * g x - b * g x) := by
      funext x
      dsimp [g]
      ring
    rw [he, integral_sub hRg (hgi.const_mul b), integral_const_mul, ht, hgm0]
    ring
  have heq := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (g x)) hsq).mp hzero
  filter_upwards [heq] with x hx
  have hx0 : g x = 0 := sq_eq_zero_iff.mp hx
  exact sub_eq_zero.mp hx0

/-- The row-stationarity and full `L²` parts of Lemma 3.2, derived from genuine free extremality. -/
theorem vertex_stationarity (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : KGraph (n+2) V) (hfree : W.homDensity μ H = 0)
    (hmax : ∀ ν : Measure Ω, IsProbabilityMeasure ν → ν ≪ μ →
      W.homDensity ν H = 0 → W.edgeDensity ν ≤ W.edgeDensity μ) :
    (∀ᵐ x ∂μ, W.rowDensity μ x = W.edgeDensity μ) ∧
      ZeroKernel.IntegralConditionallyNegative μ (W.pairKernel μ) :=
  ⟨W.rowDensity_eq_edgeDensity_ae μ H hfree hmax,
    W.pairKernel_integralConditionallyNegative μ H hfree hmax⟩

end SingletonTransfer.Structure.Hypergraphon
