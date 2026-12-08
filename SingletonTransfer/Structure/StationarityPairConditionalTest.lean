module

public import SingletonTransfer.Structure.HypergraphonConditionalPair

/-! # Testing the conditional pair density against its shared coordinate -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Function
open scoped unitInterval

universe u
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

private theorem norm_mul_le_one_of_norm_le_one {b c : ℝ} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖b*c‖ ≤ 1 := by
  rw [norm_mul]
  nlinarith [norm_nonneg b, norm_nonneg c]

/-- Conditioning the shared pair coordinate is an exact integral identity for every bounded
measurable pair test, not a stored conditional-expectation assumption. -/
theorem integral_value_mul_conditionalPairTest (W : Hypergraphon (n+3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : Ω → Ω → I → ℝ)
    (ham : Measurable (fun p : (Ω × Ω) × I => a p.1.1 p.1.2 p.2))
    (hab : ∀ x y u, ‖a x y u‖ ≤ 1) :
    (∫ x : Coordinates (n+3) (Fin (n+3)) Ω,
      W.value x * a (x.1 0) (x.1 1) (x.2 (firstPairFace n)) ∂coordinateMeasure μ) =
    ∫ p : (Ω × Ω) × I, W.conditionalPairDensity μ p.1.1 p.1.2 p.2 * a p.1.1 p.1.2 p.2
      ∂(μ.prod μ).prod (volume : Measure I) := by
  have hWnorm (x : Coordinates (n+3) (Fin (n+3)) Ω) : ‖W.value x‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (W.nonneg x)] using W.le_one x
  have hfixed (x y : Ω) :
      (∫ z : PairCompletion (n+1) Ω,
        W.value (pairCoordinates x y z) * a x y (z.2 (firstPairFace n)) ∂pairCompletionMeasure μ) =
      ∫ u : I, W.conditionalPairDensity μ x y u * a x y u := by
    let f : PairCompletion (n+1) Ω → ℝ := fun z =>
      W.value (pairCoordinates x y z) * a x y (z.2 (firstPairFace n))
    have hfm : Measurable f := by
      apply (W.measurable_value.comp (measurable_pairCoordinates.comp
        ((show Measurable (fun _ : PairCompletion (n+1) Ω => (x, y)) from measurable_const).prodMk measurable_id))).mul
      exact ham.comp (show Measurable (fun z : PairCompletion (n+1) Ω =>
        ((x, y), z.2 (firstPairFace n))) from by fun_prop)
    have hfi : Integrable f (pairCompletionMeasure μ) := by
      apply (integrable_const (1 : ℝ)).mono' hfm.aestronglyMeasurable
      exact ae_of_all _ fun z => norm_mul_le_one_of_norm_le_one (hWnorm _) (hab _ _ _)
    have hm := measurePreserving_overwritePairCoordinate (n := n) μ
    have he := integral_map_of_stronglyMeasurable
      (μ := (volume : Measure I).prod (pairCompletionMeasure (n := n+1) μ))
      hm.measurable hfm.stronglyMeasurable
    rw [hm.map_eq] at he
    have hi : Integrable (fun p : I × PairCompletion (n+1) Ω => f (overwritePairCoordinate p.1 p.2))
        ((volume : Measure I).prod (pairCompletionMeasure μ)) := hm.integrable_comp_of_integrable hfi
    rw [integral_prod _ hi] at he
    have hp (u : I) (z : PairCompletion (n+1) Ω) :
        f (overwritePairCoordinate u z) =
          W.value (pairCoordinates x y (overwritePairCoordinate u z)) * a x y u := by
      simp only [f, overwritePairCoordinate, Function.update_self]
    simp_rw [hp, integral_mul_const] at he
    exact he
  let f : Coordinates (n+3) (Fin (n+3)) Ω → ℝ := fun x =>
    W.value x * a (x.1 0) (x.1 1) (x.2 (firstPairFace n))
  have hfm : Measurable f := W.measurable_value.mul
    (ham.comp (show Measurable (fun x : Coordinates (n+3) (Fin (n+3)) Ω =>
      ((x.1 0, x.1 1), x.2 (firstPairFace n))) from by fun_prop))
  have hfi : Integrable f (coordinateMeasure μ) := by
    apply (integrable_const (1 : ℝ)).mono' hfm.aestronglyMeasurable
    exact ae_of_all _ fun x => norm_mul_le_one_of_norm_le_one (hWnorm _) (hab _ _ _)
  have hm := (measurePreserving_pairSplitEquiv (n := n+1) μ).symm
  have hi : Integrable (fun p : (Ω × Ω) × PairCompletion (n+1) Ω => f (pairSplitEquiv.symm p))
      ((μ.prod μ).prod (pairCompletionMeasure μ)) := hm.integrable_comp_of_integrable hfi
  have he := hm.integral_comp' f
  rw [integral_prod _ hi] at he
  simp only [f, pairSplitEquiv_symm_apply, pairCoordinates, Fin.cons_zero, Fin.cons_one] at he
  change (∫ p : Ω × Ω, ∫ z : PairCompletion (n+1) Ω,
    W.value (pairCoordinates p.1 p.2 z) * a p.1 p.2 (z.2 (firstPairFace n))
      ∂pairCompletionMeasure μ ∂μ.prod μ) = _ at he
  simp_rw [hfixed] at he
  have hci : Integrable (fun p : (Ω × Ω) × I =>
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 * a p.1.1 p.1.2 p.2)
      ((μ.prod μ).prod (volume : Measure I)) := by
    apply (integrable_const (1 : ℝ)).mono'
      ((W.measurable_conditionalPairDensity μ).mul ham).aestronglyMeasurable
    exact ae_of_all _ fun p => norm_mul_le_one_of_norm_le_one
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg (W.conditionalPairDensity_nonneg μ _ _ _)] using
        W.conditionalPairDensity_le_one μ p.1.1 p.1.2 p.2) (hab _ _ _)
  rw [integral_prod _ hci]
  exact he.symm

end SingletonTransfer.Structure.Hypergraphon
