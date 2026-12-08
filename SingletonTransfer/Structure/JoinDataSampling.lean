module

public import SingletonTransfer.Structure.HypergraphonJoinHomFormula
public import SingletonTransfer.Structure.SamplingKernelMeasure

/-!
# A prescribed copy sampled entirely in the actual data region

The event involves the original sampled vertex labels and the actual edge
coins. Its probability is exactly b^v(Q) times the data homomorphism density,
including all isolated vertices of Q and all shared proper-face coordinates.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling
open scoped unitInterval
attribute [local instance] Classical.propDecidable

universe u v w
variable {k q : ℕ} {Ω : Type u} [MeasurableSpace Ω]
  {U : Type v} {V : Type w}
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

def kernelJoinDataHomIndicator (W : Hypergraphon k Ω) (Q : KGraph k U) (f : U ↪ V)
    (x : SampleSpace k V (KernelJoinVertex q Ω)) : ℝ :=
  if ∀ u, (x.1.1 (f u)).2 = Sum.inl () then (W.kernelJoin q).homMapIndicator Q f x else 0

omit [DecidableEq U] [Fintype V] in
theorem measurable_kernelJoinDataHomIndicator (W : Hypergraphon k Ω)
    (Q : KGraph k U) (f : U ↪ V) : Measurable (W.kernelJoinDataHomIndicator (q := q) Q f) := by
  have hm : MeasurableSet {x : SampleSpace k V (KernelJoinVertex q Ω) |
      ∀ u, (x.1.1 (f u)).2 = Sum.inl ()} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro u
    exact measurableSet_eq_fun
      (((measurable_pi_apply (f u)).comp (measurable_fst.comp measurable_fst)).snd)
      measurable_const
  exact ((W.kernelJoin q).measurable_homMapIndicator Q f).ite hm measurable_const

theorem kernelJoinDataHomIndicator_range (W : Hypergraphon k Ω)
    (Q : KGraph k U) (f : U ↪ V) (x : SampleSpace k V (KernelJoinVertex q Ω)) :
    0 ≤ W.kernelJoinDataHomIndicator Q f x ∧ W.kernelJoinDataHomIndicator Q f x ≤ 1 := by
  unfold kernelJoinDataHomIndicator
  split_ifs
  · exact (W.kernelJoin q).homMapIndicator_range Q f x
  · norm_num

theorem integrable_kernelJoinDataHomIndicator (W : Hypergraphon k Ω)
    (Q : KGraph k U) (f : U ↪ V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) :
    Integrable (W.kernelJoinDataHomIndicator (q := q) Q f)
      (sampleMeasure (kernelJoinMeasure μ q b w)) := by
  let := kernelJoinLabelMeasure_probability b w hb hw hmass
  exact integrable_of_range_unit (W.measurable_kernelJoinDataHomIndicator Q f)
    (W.kernelJoinDataHomIndicator_range Q f)

/-- Exact prescribed-copy expectation under the genuine joined sampling law. -/
theorem integral_kernelJoinDataHomIndicator (W : Hypergraphon k Ω)
    (Q : KGraph k U) (f : U ↪ V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) :
    (∫ x, W.kernelJoinDataHomIndicator Q f x ∂sampleMeasure (kernelJoinMeasure μ q b w)) =
      b ^ Fintype.card U * W.homDensity μ Q := by
  let := kernelJoinLabelMeasure_probability b w hb hw hmass
  rw [sampleMeasure, integral_prod _
    (W.integrable_kernelJoinDataHomIndicator Q f μ b w hb hw hmass)]
  have hcoin (x : Coordinates k V (KernelJoinVertex q Ω)) :
      (∫ coins, W.kernelJoinDataHomIndicator Q f (x, coins)
        ∂Measure.pi (fun _ : EdgeSet k V => (volume : Measure I))) =
      if ∀ u, (x.1 (f u)).2 = Sum.inl ()
        then (W.kernelJoin q).homIntegrand Q (restrict f x) else 0 := by
    by_cases h : ∀ u, (x.1 (f u)).2 = Sum.inl ()
    · simp only [kernelJoinDataHomIndicator, ite_eq_left h]
      exact (W.kernelJoin q).integral_homMapIndicator_coins Q f x
    · simp only [kernelJoinDataHomIndicator, ite_eq_right h, integral_zero]
  simp_rw [hcoin]
  let g : Coordinates k U (KernelJoinVertex q Ω) → ℝ := fun x =>
    if ∀ u, (x.1 u).2 = Sum.inl () then (W.kernelJoin q).homIntegrand Q x else 0
  have hg : Measurable g := by
    have hm : MeasurableSet {x : Coordinates k U (KernelJoinVertex q Ω) |
        ∀ u, (x.1 u).2 = Sum.inl ()} := by
      simp only [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro u
      exact measurableSet_eq_fun (((measurable_pi_apply u).comp measurable_fst).snd)
        measurable_const
    exact ((W.kernelJoin q).measurable_homIntegrand Q).ite hm measurable_const
  change (∫ x, g (restrict f x) ∂coordinateMeasure (kernelJoinMeasure μ q b w)) = _
  rw [integral_restrict _ f hg]
  simpa only [g, funext_iff] using
    W.integral_kernelJoin_allData_homIntegrand Q μ b w hb hw hmass

end SingletonTransfer.Structure.Hypergraphon
