module

public import SingletonTransfer.Structure.SamplingMixture

/-! # Almost-everywhere transfer through an actual finite coordinate mixture -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling
open scoped BigOperators unitInterval ENNReal

universe u v w
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {L : Type v} [Fintype L]
variable {V : Type w} [Fintype V] [DecidableEq V]

/-- All edge coordinates of a finite vertex-law mixture split into their
genuine conditional product laws, with the proper-face coordinates retained. -/
theorem coordinateMeasure_mixtureMeasure (weights : L → ℝ) (ν : L → Measure Ω)
    [∀ l, IsProbabilityMeasure (ν l)] :
    coordinateMeasure (k := k) (V := V) (mixtureMeasure weights ν) =
      ∑ f : V → L, (∏ a, ENNReal.ofReal (weights (f a))) •
        coordinateMeasureWith (fun a => ν (f a)) := by
  unfold coordinateMeasure
  have hpi : Measure.pi (fun _ : V => mixtureMeasure weights ν) =
      ∑ f : V → L, (∏ a, ENNReal.ofReal (weights (f a))) • Measure.pi (fun a => ν (f a)) := by
    convert pi_mixtureMeasure weights ν using 1
    exact Finset.sum_congr (by ext f; simp) (fun _ _ => rfl)
  rw [hpi, ← Measure.sum_fintype, Measure.prod_sum_left]
  simp_rw [Measure.prod_smul_left]
  rw [Measure.sum_fintype]
  rfl

/-- A property true under every conditional coordinate law is true under
the original finite mixture law. No property of the sampling model is assumed. -/
theorem ae_coordinateMeasure_mixtureMeasure (weights : L → ℝ) (ν : L → Measure Ω)
    [∀ l, IsProbabilityMeasure (ν l)] {P : Coordinates k V Ω → Prop}
    (hP : ∀ f : V → L, ∀ᵐ x ∂coordinateMeasureWith (fun a => ν (f a)), P x) :
    ∀ᵐ x ∂coordinateMeasure (mixtureMeasure weights ν), P x := by
  rw [coordinateMeasure_mixtureMeasure, ae_finsetSum_measure_iff]
  exact fun f _ => Measure.ae_smul_measure (hP f) _

/-- Bounded coordinate functions integrate by the exact finite conditional
mixture formula, for any finite test vertex set. -/
theorem integral_coordinateMeasure_mixtureMeasure (weights : L → ℝ)
    (hw : ∀ l, 0 ≤ weights l) (ν : L → Measure Ω)
    [∀ l, IsProbabilityMeasure (ν l)] {g : Coordinates k V Ω → ℝ}
    (hgm : Measurable g) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    (∫ x, g x ∂coordinateMeasure (mixtureMeasure weights ν)) =
      ∑ f : V → L, (∏ a, weights (f a)) *
        ∫ x, g x ∂coordinateMeasureWith (fun a => ν (f a)) := by
  rw [coordinateMeasure_mixtureMeasure]
  rw [integral_finsetSum_measure (fun f _ =>
    (integrable_of_range_unit hgm hg).smul_measure
      (ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)))]
  simp only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (hw _)]

end SingletonTransfer.Structure.Hypergraphon
