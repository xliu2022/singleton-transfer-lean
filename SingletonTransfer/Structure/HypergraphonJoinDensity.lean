module

public import SingletonTransfer.Structure.HypergraphonJoinCoordinates
public import SingletonTransfer.Constructions.RootCapacity

/-! # The exact density of the actual measurable join -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Palette
open scoped BigOperators unitInterval

universe u
variable {k q : ℕ} {Ω : Type u} [MeasurableSpace Ω]
attribute [local instance] Classical.propDecidable

theorem joinLabel_not_hasRoot_iff (l : Fin k → JoinLabel q) :
    ¬ HasRoot l ↔ l = fun _ => Sum.inl () := by
  constructor
  · intro h
    funext i
    cases hi : l i with
    | inl d => cases d; rfl
    | inr r => exact (h ⟨i, r, hi⟩).elim
  · rintro rfl
    exact not_hasRoot_inl (fun _ => ())

theorem sum_kernelJoin_mixed (b w : ℝ) :
    (∑ l : Fin k → JoinLabel q, (∏ v, kernelJoinLabelWeight q b w (l v)) *
      (if HasRoot l ∧ DistinctRoots l then 1 else 0)) =
    rootPolynomial q k b (fun _ => w) - b ^ k := by
  rw [rootPolynomial_eq]
  have h : (∑ l : Fin k → JoinLabel q, (∏ v, kernelJoinLabelWeight q b w (l v)) *
      (if HasRoot l ∧ DistinctRoots l then 1 else 0)) =
      weightedValue (mixedRoots k q Unit) (kernelJoinLabelWeight q b w) := by
    simp only [weightedValue, mixedRoots, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  rw [h]
  unfold kernelJoinLabelWeight
  ring

theorem sum_kernelJoin_allData (b w a : ℝ) :
    (∑ l : Fin k → JoinLabel q, (∏ v, kernelJoinLabelWeight q b w (l v)) *
      (if ¬HasRoot l then a else 0)) = b ^ k * a := by
  simp_rw [joinLabel_not_hasRoot_iff]
  simp [mul_ite, kernelJoinLabelWeight]

/-- The finite label cap, applicable also to an arbitrary conditional mixture. -/
theorem sum_kernelJoin_labelRule (b w a : ℝ) :
    (∑ l : Fin k → JoinLabel q, (∏ v, kernelJoinLabelWeight q b w (l v)) *
      (if HasRoot l then (if DistinctRoots l then 1 else 0) else a)) =
      rootPolynomial q k b (fun _ => w) - b ^ k + b ^ k * a := by
  have h (l : Fin k → JoinLabel q) :
      (if HasRoot l then (if DistinctRoots l then (1 : ℝ) else 0) else a) =
        (if HasRoot l ∧ DistinctRoots l then 1 else 0) +
          (if ¬HasRoot l then a else 0) := by
    by_cases hr : HasRoot l <;> by_cases hd : DistinctRoots l <;> simp [hr, hd]
  simp_rw [h, mul_add]
  rw [Finset.sum_add_distrib, sum_kernelJoin_mixed, sum_kernelJoin_allData]

theorem sum_kernelJoin_labelRule_phiObjective (s a : ℝ) :
    (∑ l : Fin k → JoinLabel q, (∏ v, kernelJoinLabelWeight q (1-s) (s/q) (l v)) *
      (if HasRoot l then (if DistinctRoots l then 1 else 0) else a)) =
      phiObjective q k a s := by
  rw [sum_kernelJoin_labelRule, rootPolynomial_uniform]
  unfold phiObjective
  ring

theorem integral_kernelJoin_value_glue (W : Hypergraphon k Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (l : Fin k → JoinLabel q) :
    (∫ x, (W.kernelJoin q).value (kernelJoinGlue l x) ∂coordinateMeasure μ) =
      (if HasRoot l ∧ DistinctRoots l then 1 else 0) +
        if l = (fun _ => Sum.inl ()) then W.edgeDensity μ else 0 := by
  change (∫ x : Coordinates k (Fin k) Ω,
    if HasRoot l then (if DistinctRoots l then 1 else 0) else W.value x
      ∂coordinateMeasure μ) = _
  by_cases hr : HasRoot l
  · have hne : l ≠ (fun _ => Sum.inl ()) := fun h =>
      (joinLabel_not_hasRoot_iff l).mpr h hr
    by_cases hd : DistinctRoots l <;> simp [hr, hd, hne]
  · have he := (joinLabel_not_hasRoot_iff l).mp hr
    simp only [hr, ite_false, false_and, zero_add]
    rw [ite_eq_left he]
    rfl

/-- The density polynomial is obtained from the actual product sampling measure. -/
theorem kernelJoin_edgeDensity (W : Hypergraphon k Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ)
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) :
    (W.kernelJoin q).edgeDensity (kernelJoinMeasure μ q b w) =
      rootPolynomial q k b (fun _ => w) - b ^ k + b ^ k * W.edgeDensity μ := by
  let := kernelJoinLabelMeasure_probability b w hb hw hmass
  have hi : Integrable (W.kernelJoin q).value
      (coordinateMeasure (kernelJoinMeasure μ q b w)) := by
    apply (integrable_const (1 : ℝ)).mono'
      (W.kernelJoin q).measurable_value.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg ((W.kernelJoin q).nonneg x)] using
        (W.kernelJoin q).le_one x
  rw [edgeDensity, integral_kernelJoin_split μ b w hb hw _ hi]
  simp_rw [integral_kernelJoin_value_glue, mul_add]
  rw [Finset.sum_add_distrib]
  have hmixed : (∑ l : Fin k → JoinLabel q,
      (∏ v, kernelJoinLabelWeight q b w (l v)) *
        (if HasRoot l ∧ DistinctRoots l then 1 else 0)) =
      weightedValue (mixedRoots k q Unit) (kernelJoinLabelWeight q b w) := by
    simp only [weightedValue, mixedRoots, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  have hdata : (∑ l : Fin k → JoinLabel q,
      (∏ v, kernelJoinLabelWeight q b w (l v)) *
        (if l = (fun _ => Sum.inl ()) then W.edgeDensity μ else 0)) =
      b ^ k * W.edgeDensity μ := by
    simp [mul_ite, kernelJoinLabelWeight]
  rw [hmixed, hdata, rootPolynomial_eq]
  unfold kernelJoinLabelWeight
  ring

/-- In the manuscript's total-root-mass parameter, the actual join has density `Φ_s`. -/
theorem kernelJoin_edgeDensity_phiObjective (W : Hypergraphon k Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hq : 0 < q) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (W.kernelJoin q).edgeDensity (kernelJoinMeasure μ q (1-s) (s/q)) =
      phiObjective q k (W.edgeDensity μ) s := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  rw [W.kernelJoin_edgeDensity μ (1-s) (s/q) (sub_nonneg.mpr hs1)
    (div_nonneg hs0 (Nat.cast_nonneg q)) (by field_simp; ring), rootPolynomial_uniform]
  unfold phiObjective
  ring

end SingletonTransfer.Structure.Hypergraphon
