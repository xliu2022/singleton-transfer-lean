module

public import SingletonTransfer.Structure.TransversalRestriction
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exact conditioning of edge coordinates and convergence of retained-region density -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Set Filter
open scoped unitInterval ENNReal BigOperators Topology

universe u
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]

def allVerticesIn (k : ℕ) (A : Set Ω) : Set (Coordinates k (Fin k) Ω) :=
  (Set.univ.pi fun _ : Fin k => A) ×ˢ Set.univ

theorem measurableSet_allVerticesIn (A : Set Ω) (hA : MeasurableSet A) :
    MeasurableSet (allVerticesIn k A) := (MeasurableSet.univ_pi (fun _ => hA)).prod MeasurableSet.univ

theorem measure_allVerticesIn (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) :
    coordinateMeasure (k := k) μ (allVerticesIn k A) = (μ A)^k := by
  simp only [coordinateMeasure, allVerticesIn, Measure.prod_prod, Measure.pi_pi,
    measure_univ, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Conditioning every independent vertex on a region is exactly conditioning the full
edge-coordinate law on the event that all of its vertices lie in that region. -/
theorem coordinateMeasure_cond (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Set Ω) (hpos : 0 < μ A) :
    coordinateMeasure (k := k) μ[|A] = (coordinateMeasure (k := k) μ)[|allVerticesIn k A] := by
  let _ := cond_isProbabilityMeasure (ne_of_gt hpos)
  have hpi : Measure.pi (fun _ : Fin k => μ[|A]) =
      (μ A)⁻¹^k • Measure.pi (fun _ : Fin k => μ.restrict A) := by
    apply Measure.pi_eq
    intro s hs
    simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ProbabilityTheory.cond,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold coordinateMeasure
  rw [hpi, Measure.prod_smul_left, ← Measure.restrict_pi_pi,
    Measure.restrict_prod_eq_prod_univ]
  change (μ A)⁻¹^k • (coordinateMeasure (k := k) μ).restrict (allVerticesIn k A) =
    (coordinateMeasure (k := k) μ)[|allVerticesIn k A]
  rw [ProbabilityTheory.cond, measure_allVerticesIn, ENNReal.inv_pow]

private theorem integral_cond_sub_integral_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ)
    (hf : Measurable f) (hbound : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (A : Set X) (hA : MeasurableSet A) (hpos : 0 < μ A) :
    |(∫ x, f x ∂μ[|A]) - ∫ x, f x ∂μ| ≤ 1 - μ.real A := by
  let _ := cond_isProbabilityMeasure (ne_of_gt hpos)
  have hi : Integrable f μ := integrable_of_range_unit hf hbound
  have hci : Integrable f μ[|A] := integrable_of_range_unit hf hbound
  have hq0 : 0 ≤ ∫ x, f x ∂μ[|A] := integral_nonneg (fun x => (hbound x).1)
  have hq1 : (∫ x, f x ∂μ[|A]) ≤ 1 := by
    simpa using integral_mono hci (integrable_const (1 : ℝ)) (fun x => (hbound x).2)
  have hr0 : 0 ≤ ∫ x in Aᶜ, f x ∂μ := integral_nonneg (fun x => (hbound x).1)
  have hr1 : (∫ x in Aᶜ, f x ∂μ) ≤ 1 - μ.real A := by
    have h := integral_mono hi.integrableOn (integrable_const (1 : ℝ)) (fun x => (hbound x).2)
      (μ := μ.restrict Aᶜ)
    simpa only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one,
      measureReal_compl hA, probReal_univ] using h
  have hspos : 0 < μ.real A := ENNReal.toReal_pos (ne_of_gt hpos) (measure_ne_top μ A)
  have hsle : μ.real A ≤ 1 := measureReal_le_one
  have he : μ.real A * (∫ x, f x ∂μ[|A]) + (∫ x in Aᶜ, f x ∂μ) = ∫ x, f x ∂μ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    have hm : μ.real A * ((μ A).toReal⁻¹ * ∫ x in A, f x ∂μ) = ∫ x in A, f x ∂μ := by
      change μ.real A * ((μ.real A)⁻¹ * _) = _
      field_simp [ne_of_gt hspos]
    rw [hm]
    exact integral_add_compl hA hi
  apply abs_le.mpr
  constructor <;> nlinarith only [he, hq0, hq1, hr0, hr1, hsle]

/-- The sharp loss from restricting the vertex law is the probability that some vertex
lies outside the retained region. -/
theorem edgeDensity_cond_sub_le (W : Hypergraphon k Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (hpos : 0 < μ A) :
    |W.edgeDensity μ[|A] - W.edgeDensity μ| ≤ 1 - (μ.real A)^k := by
  have hEpos : 0 < coordinateMeasure (k := k) μ (allVerticesIn k A) := by
    rw [measure_allVerticesIn]
    exact ENNReal.pow_pos hpos k
  have h := integral_cond_sub_integral_bound (coordinateMeasure (k := k) μ) W.value
    W.measurable_value (fun x => ⟨W.nonneg x, W.le_one x⟩)
    (allVerticesIn k A) (measurableSet_allVerticesIn A hA) hEpos
  rw [← coordinateMeasure_cond μ A hpos] at h
  simpa only [edgeDensity, measureReal_def, measure_allVerticesIn, ENNReal.toReal_pow] using h

/-- Retained regions of mass tending to one have edge density tending to the original density. -/
theorem tendsto_edgeDensity_cond_of_mass (W : Hypergraphon k Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Set Ω)
    (hA : ∀ j, MeasurableSet (A j))
    (hmass : Tendsto (fun j => μ.real (A j)) atTop (𝓝 1)) :
    Tendsto (fun j => W.edgeDensity μ[|A j]) atTop (𝓝 (W.edgeDensity μ)) := by
  have hpos : ∀ᶠ j in atTop, 0 < μ (A j) := by
    filter_upwards [hmass.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))] with j hj
    exact ENNReal.toReal_pos_iff.mp hj |>.1.bot_lt
  have herror : Tendsto (fun j => 1 - (μ.real (A j))^k) atTop (𝓝 0) := by
    simpa only [one_pow, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hmass.pow k)
  have hz : Tendsto (fun j => ‖W.edgeDensity μ[|A j] - W.edgeDensity μ‖) atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ herror
    filter_upwards [hpos] with j hj
    exact W.edgeDensity_cond_sub_le μ (A j) (hA j) hj
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hz

end SingletonTransfer.Structure.Hypergraphon
