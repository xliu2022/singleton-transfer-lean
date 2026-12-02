module

public import SingletonTransfer.Density.SamplingProbability
public import SingletonTransfer.Density.FiniteSamplingMoments
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Actual finite Hoeffding bounds for arbitrary bounded completion weights -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.SamplingProbability

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

universe u v

section Measurable

variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
  [MeasurableSpace V] [MeasurableSingletonClass V]

omit [DecidableEq V] [Nonempty V] in
theorem integral_bounded_uniform (w : V → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, w x ∂uniformOn (Set.univ : Set V) = finiteMean w := by
  have hint : Integrable w (uniformOn (Set.univ : Set V)) :=
    Integrable.of_bound (measurable_of_finite w).aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hw x).1] using (hw x).2)
  rw [integral_fintype hint]
  have hatom (x : V) : (uniformOn (Set.univ : Set V)).real {x} = 1/Fintype.card V := by
    simpa only [Finset.coe_singleton, Finset.card_singleton, Nat.cast_one] using
      uniformOn_real_finset ({x} : Finset V)
  simp only [hatom, smul_eq_mul, ← Finset.mul_sum, finiteMean]
  ring

omit [DecidableEq V] in
theorem centered_weight_subgaussian (w : V → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF (fun x => finiteMean w - w x) (1/4)
      (uniformOn (Set.univ : Set V)) := by
  have hmeas : AEMeasurable w (uniformOn (Set.univ : Set V)) :=
    (measurable_of_finite w).aemeasurable
  have h := hasSubgaussianMGF_of_mem_Icc hmeas (ae_of_all _ hw)
  convert h.neg using 1
  · funext x
    change finiteMean w - w x = -(w x - ∫ y, w y ∂uniformOn (Set.univ : Set V))
    rw [integral_bounded_uniform w hw]
    ring
  · norm_num

omit [DecidableEq V] in
theorem iid_weights_lower_tail {ι : Type v} [Fintype ι]
    (w : V → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    (uniformOn (Set.univ : Set (ι → V))).real
      {f | r ≤ (Fintype.card ι : ℝ) * finiteMean w - ∑ i, w (f i)} ≤
        Real.exp (-2*r^2/Fintype.card ι) := by
  let μ : Measure V := uniformOn Set.univ
  let Y : V → ℝ := fun x => finiteMean w - w x
  have hY : AEMeasurable Y μ := (measurable_of_finite Y).aemeasurable
  have hind : iIndepFun (fun (i : ι) (f : ι → V) => Y (f i))
      (Measure.pi (fun _ : ι => μ)) := iIndepFun_pi (fun _ => hY)
  have hsub : ∀ i : ι, HasSubgaussianMGF (fun f : ι → V => Y (f i)) (1/4)
      (Measure.pi (fun _ : ι => μ)) := by
    intro i
    have hh : HasSubgaussianMGF Y (1/4)
        ((Measure.pi (fun _ : ι => μ)).map (fun f : ι → V => f i)) := by
      rw [(measurePreserving_eval (fun _ : ι => μ) i).map_eq]
      exact centered_weight_subgaussian w hw
    exact HasSubgaussianMGF.of_map (μ := Measure.pi (fun _ : ι => μ))
      (X := Y) (Y := fun f : ι → V => f i) (measurable_pi_apply i).aemeasurable hh
  have hh := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
    (s := Finset.univ) (c := fun _ : ι => (1/4 : ℝ≥0)) (fun i _ => hsub i) hr
  have hμ : uniformOn (Set.univ : Set (ι → V)) = Measure.pi (fun _ : ι => μ) := by
    simpa [μ] using (uniformOn_pi (f := fun _ : ι => (Set.univ : Set V)))
  rw [hμ]
  have hevent : {f : ι → V | r ≤ (Fintype.card ι : ℝ) * finiteMean w - ∑ i, w (f i)} =
      {f : ι → V | r ≤ ∑ i, Y (f i)} := by
    ext f
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hevent]
  have hden : 2 * (↑(∑ _i : ι, (1/4 : ℝ≥0)) : ℝ) = (Fintype.card ι : ℝ)/2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    ring
  rw [hden] at hh
  convert hh using 1
  congr 1
  rw [div_div_eq_mul_div]
  ring

end Measurable

theorem finiteProb_weights_lower_tail {V : Type u} {ι : Type v}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [DecidableEq ι]
    (w : V → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    finiteProb (fun f : ι → V =>
      r ≤ (Fintype.card ι : ℝ) * finiteMean w - ∑ i, w (f i)) ≤
      Real.exp (-2*r^2/Fintype.card ι) := by
  classical
  let : MeasurableSpace V := ⊤
  have h := iid_weights_lower_tail (ι := ι) w hw hr
  rw [uniformOn_real_event] at h
  exact h

end SingletonTransfer.SamplingProbability
