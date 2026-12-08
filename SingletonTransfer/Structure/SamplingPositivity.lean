module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-!
# Positivity under independent duplication and extension

These are integral statements on the actual product probability spaces.
They supply the analytic steps in vertex duplication and in extending an
uncovered pair with independent fresh coordinates. The positivity argument
uses equality or inclusion of positive supports, so no quantitative Jensen
bound is needed.
-/

@[expose] public section

namespace SingletonTransfer.Structure.Sampling

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

universe u v w
variable {X : Type u} [MeasurableSpace X] {μ : Measure X}

/-- Raising one nonnegative factor to any natural power preserves positivity
of its weighted integral, provided the resulting function is integrable. -/
theorem integral_mul_pow_pos {Z L : X → ℝ} (hZ : ∀ x, 0 ≤ Z x)
    (hL : ∀ x, 0 ≤ L x) (k : ℕ)
    (h1 : Integrable (fun x => Z x * L x) μ)
    (hk : Integrable (fun x => Z x * L x ^ k) μ)
    (hpos : 0 < ∫ x, Z x * L x ∂μ) :
    0 < ∫ x, Z x * L x ^ k ∂μ := by
  have hsupport := (integral_pos_iff_support_of_nonneg
    (fun x => mul_nonneg (hZ x) (hL x)) h1).mp hpos
  apply (integral_pos_iff_support_of_nonneg
    (fun x => mul_nonneg (hZ x) (pow_nonneg (hL x) k)) hk).mpr
  apply hsupport.trans_le
  apply measure_mono
  intro x hx
  change Z x * L x ≠ 0 at hx
  change Z x * L x ^ k ≠ 0
  exact mul_ne_zero (mul_ne_zero_iff.mp hx).1 (pow_ne_zero _ (mul_ne_zero_iff.mp hx).2)

theorem integrable_of_range_unit [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hbound : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f μ := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (hbound x).1]
  exact (hbound x).2

section Duplication

variable [IsFiniteMeasure μ]
variable {Y : Type v} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]

/-- Independent copies of the incident coordinate block, while the base
coordinates and all nonincident factors remain shared. -/
def duplicateIntegrand (Z : X → ℝ) (F : X × Y → ℝ) (k : ℕ)
    (p : X × (Fin k → Y)) : ℝ := Z p.1 * ∏ i, F (p.1, p.2 i)

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem duplicateIntegrand_range {Z : X → ℝ} {F : X × Y → ℝ}
    (hZ : ∀ x, 0 ≤ Z x ∧ Z x ≤ 1) (hF : ∀ p, 0 ≤ F p ∧ F p ≤ 1)
    (k : ℕ) (p : X × (Fin k → Y)) :
    0 ≤ duplicateIntegrand Z F k p ∧ duplicateIntegrand Z F k p ≤ 1 := by
  have hp0 : 0 ≤ ∏ i : Fin k, F (p.1, p.2 i) :=
    Finset.prod_nonneg (fun i _ => (hF (p.1, p.2 i)).1)
  have hp1 : (∏ i : Fin k, F (p.1, p.2 i)) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => (hF (p.1, p.2 i)).1)
      (fun i _ => (hF (p.1, p.2 i)).2)
  exact ⟨mul_nonneg (hZ p.1).1 hp0, (mul_le_of_le_one_left hp0 (hZ p.1).2).trans hp1⟩

private theorem duplicateIntegrand_measurable {Z : X → ℝ} {F : X × Y → ℝ}
    (hZ : Measurable Z) (hF : Measurable F) (k : ℕ) :
    Measurable (duplicateIntegrand Z F k) := by
  apply (hZ.comp measurable_fst).mul
  exact Finset.measurable_prod Finset.univ fun i _ =>
    hF.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- Fubini computes the density of the independently duplicated system. -/
theorem integral_duplicateIntegrand {Z : X → ℝ} {F : X × Y → ℝ}
    (hZm : Measurable Z) (hFm : Measurable F)
    (hZ : ∀ x, 0 ≤ Z x ∧ Z x ≤ 1) (hF : ∀ p, 0 ≤ F p ∧ F p ≤ 1) (k : ℕ) :
    (∫ p, duplicateIntegrand Z F k p ∂μ.prod (Measure.pi fun _ : Fin k => ν)) =
      ∫ x, Z x * (∫ y, F (x, y) ∂ν) ^ k ∂μ := by
  have hi : Integrable (duplicateIntegrand Z F k)
      (μ.prod (Measure.pi fun _ : Fin k => ν)) :=
    integrable_of_range_unit (duplicateIntegrand_measurable hZm hFm k)
      (duplicateIntegrand_range hZ hF k)
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  simp only [duplicateIntegrand, integral_const_mul]
  rw [integral_fintype_prod_eq_pow (ι := Fin k) (fun y : Y => F (x, y)), Fintype.card_fin]

/-- Duplicating a coordinate block any finite number of times preserves
positive density. In the hypergraphon application the block consists of all
coordinates incident to a chosen vertex. -/
theorem integral_duplicateIntegrand_pos {Z : X → ℝ} {F : X × Y → ℝ}
    (hZm : Measurable Z) (hFm : Measurable F)
    (hZ : ∀ x, 0 ≤ Z x ∧ Z x ≤ 1) (hF : ∀ p, 0 ≤ F p ∧ F p ≤ 1)
    (hpos : 0 < ∫ p : X × Y, Z p.1 * F p ∂μ.prod ν) (k : ℕ) :
    0 < ∫ p, duplicateIntegrand Z F k p ∂μ.prod (Measure.pi fun _ : Fin k => ν) := by
  let L : X → ℝ := fun x => ∫ y, F (x, y) ∂ν
  have hLm : Measurable L := hFm.stronglyMeasurable.integral_prod_right'.measurable
  have hL : ∀ x, 0 ≤ L x ∧ L x ≤ 1 := by
    intro x
    refine ⟨integral_nonneg (fun y => (hF (x, y)).1), ?_⟩
    have hi : Integrable (fun y => F (x, y)) ν :=
      integrable_of_range_unit (hFm.comp measurable_prodMk_left) (fun y => hF (x, y))
    have hle := integral_mono hi (integrable_const (1 : ℝ)) (fun y => (hF (x, y)).2)
    simpa [L] using hle
  have h1 : Integrable (fun x => Z x * L x) μ :=
    integrable_of_range_unit (hZm.mul hLm) (fun x =>
      ⟨mul_nonneg (hZ x).1 (hL x).1,
        (mul_le_of_le_one_left (hL x).1 (hZ x).2).trans (hL x).2⟩)
  have hk : Integrable (fun x => Z x * L x ^ k) μ :=
    integrable_of_range_unit (hZm.mul (hLm.pow_const k)) (fun x =>
      ⟨mul_nonneg (hZ x).1 (pow_nonneg (hL x).1 k),
        (mul_le_of_le_one_left (pow_nonneg (hL x).1 k) (hZ x).2).trans
          (pow_le_one₀ (hL x).1 (hL x).2)⟩)
  have horiginal : (∫ p : X × Y, Z p.1 * F p ∂μ.prod ν) = ∫ x, Z x * L x ∂μ := by
    have hi : Integrable (fun p : X × Y => Z p.1 * F p) (μ.prod ν) :=
      integrable_of_range_unit ((hZm.comp measurable_fst).mul hFm) (fun p =>
        ⟨mul_nonneg (hZ p.1).1 (hF p).1,
          (mul_le_of_le_one_left (hF p).1 (hZ p.1).2).trans (hF p).2⟩)
    rw [integral_prod _ hi]
    simp only [L, integral_const_mul]
  rw [integral_duplicateIntegrand hZm hFm hZ hF k]
  exact integral_mul_pow_pos (fun x => (hZ x).1) (fun x => (hL x).1) k h1 hk
    (horiginal ▸ hpos)

end Duplication

end SingletonTransfer.Structure.Sampling
