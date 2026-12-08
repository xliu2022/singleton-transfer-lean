module

public import SingletonTransfer.Structure.SamplingPositivity

/-!
# Independently completing finitely many exposed pairs

Conditioned on the old coordinates, each extension uses its own fresh
coordinate block. Fubini gives the product of the actual conditional
completion integrals. Their positivity on a positive-density base event makes
the joint extended event have positive density.
-/

@[expose] public section

namespace SingletonTransfer.Structure.Sampling

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

universe u v w
variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {I : Type v} [Fintype I] {Y : I → Type w} [∀ i, MeasurableSpace (Y i)]
variable {ν : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (ν i)]

/-- One independent fresh block per requested extension. -/
def extensionIntegrand (Z : X → ℝ) (F : ∀ i, X × Y i → ℝ)
    (p : X × (∀ i, Y i)) : ℝ := Z p.1 * ∏ i, F i (p.1, p.2 i)

omit [MeasurableSpace X] [∀ i, MeasurableSpace (Y i)] in
private theorem extensionIntegrand_range {Z : X → ℝ} {F : ∀ i, X × Y i → ℝ}
    (hZ : ∀ x, 0 ≤ Z x ∧ Z x ≤ 1) (hF : ∀ i p, 0 ≤ F i p ∧ F i p ≤ 1)
    (p : X × (∀ i, Y i)) :
    0 ≤ extensionIntegrand Z F p ∧ extensionIntegrand Z F p ≤ 1 := by
  have hp0 : 0 ≤ ∏ i, F i (p.1, p.2 i) :=
    Finset.prod_nonneg (fun i _ => (hF i (p.1, p.2 i)).1)
  have hp1 : (∏ i, F i (p.1, p.2 i)) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => (hF i (p.1, p.2 i)).1)
      (fun i _ => (hF i (p.1, p.2 i)).2)
  exact ⟨mul_nonneg (hZ p.1).1 hp0, (mul_le_of_le_one_left hp0 (hZ p.1).2).trans hp1⟩

private theorem extensionIntegrand_measurable {Z : X → ℝ} {F : ∀ i, X × Y i → ℝ}
    (hZ : Measurable Z) (hF : ∀ i, Measurable (F i)) :
    Measurable (extensionIntegrand Z F) := by
  apply (hZ.comp measurable_fst).mul
  exact Finset.measurable_prod Finset.univ fun i _ =>
    (hF i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- Independence of the fresh blocks gives the conditional product formula. -/
theorem integral_extensionIntegrand {Z : X → ℝ} {F : ∀ i, X × Y i → ℝ}
    (hZm : Measurable Z) (hFm : ∀ i, Measurable (F i))
    (hZ : ∀ x, 0 ≤ Z x ∧ Z x ≤ 1) (hF : ∀ i p, 0 ≤ F i p ∧ F i p ≤ 1) :
    (∫ p, extensionIntegrand Z F p ∂μ.prod (Measure.pi ν)) =
      ∫ x, Z x * ∏ i, (∫ y, F i (x, y) ∂ν i) ∂μ := by
  have hi : Integrable (extensionIntegrand Z F) (μ.prod (Measure.pi ν)) :=
    integrable_of_range_unit (extensionIntegrand_measurable hZm hFm)
      (extensionIntegrand_range hZ hF)
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  simp only [extensionIntegrand, integral_const_mul]
  rw [integral_fintype_prod_eq_prod (fun i y => F i (x, y))]

/-- Every one of finitely many conditionally positive independent extensions
can occur jointly on a positive-density base event. -/
theorem integral_extensionIntegrand_pos {Z : X → ℝ} {F : ∀ i, X × Y i → ℝ}
    (hZm : Measurable Z) (hFm : ∀ i, Measurable (F i))
    (hZ : ∀ x, 0 ≤ Z x ∧ Z x ≤ 1) (hF : ∀ i p, 0 ≤ F i p ∧ F i p ≤ 1)
    (hbase : 0 < ∫ x, Z x ∂μ)
    (hcompletion : ∀ᵐ x ∂μ, 0 < Z x → ∀ i, 0 < ∫ y, F i (x, y) ∂ν i) :
    0 < ∫ p, extensionIntegrand Z F p ∂μ.prod (Measure.pi ν) := by
  let L : I → X → ℝ := fun i x => ∫ y, F i (x, y) ∂ν i
  have hLm : ∀ i, Measurable (L i) :=
    fun i => (hFm i).stronglyMeasurable.integral_prod_right'.measurable
  have hL : ∀ i x, 0 ≤ L i x ∧ L i x ≤ 1 := by
    intro i x
    refine ⟨integral_nonneg (fun y => (hF i (x, y)).1), ?_⟩
    have hi : Integrable (fun y => F i (x, y)) (ν i) :=
      integrable_of_range_unit ((hFm i).comp measurable_prodMk_left) (fun y => hF i (x, y))
    have hle := integral_mono hi (integrable_const (1 : ℝ)) (fun y => (hF i (x, y)).2)
    simpa [L] using hle
  have hprod0 : ∀ x, 0 ≤ ∏ i, L i x :=
    fun x => Finset.prod_nonneg (fun i _ => (hL i x).1)
  have hprod1 : ∀ x, (∏ i, L i x) ≤ 1 :=
    fun x => Finset.prod_le_one₀ (fun i _ => (hL i x).1) (fun i _ => (hL i x).2)
  have hG : Integrable (fun x => Z x * ∏ i, L i x) μ :=
    integrable_of_range_unit (hZm.mul (Finset.measurable_prod Finset.univ (fun i _ => hLm i)))
      (fun x => ⟨mul_nonneg (hZ x).1 (hprod0 x),
        (mul_le_of_le_one_left (hprod0 x) (hZ x).2).trans (hprod1 x)⟩)
  rw [integral_extensionIntegrand hZm hFm hZ hF]
  apply (integral_pos_iff_support_of_nonneg
    (fun x => mul_nonneg (hZ x).1 (hprod0 x)) hG).mpr
  have hsupport := (integral_pos_iff_support_of_nonneg (fun x => (hZ x).1)
    (integrable_of_range_unit hZm hZ)).mp hbase
  apply hsupport.trans_le
  apply measure_mono_ae
  filter_upwards [hcompletion] with x hx
  intro hxZ
  change Z x ≠ 0 at hxZ
  change Z x * ∏ i, L i x ≠ 0
  have hZpos : 0 < Z x := lt_of_le_of_ne (hZ x).1 (Ne.symm hxZ)
  apply mul_ne_zero hxZ
  exact ne_of_gt (Finset.prod_pos (fun i _ => hx hZpos i))

end SingletonTransfer.Structure.Sampling
