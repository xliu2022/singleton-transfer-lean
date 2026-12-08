module

public import SingletonTransfer.Structure.SamplingCoordinateMixture
public import SingletonTransfer.Structure.SamplingWeightedExpectation
public import SingletonTransfer.Structure.TemplateKernel
public import SingletonTransfer.Structure.HypergraphonJoinHomFormula

/-!
# Actual binary conditional edge laws determine the full finite-template profile

Every finite test is handled, with isolated vertices and shared face
coordinates retained.  The input is the true conditional edge integral;
the resulting homomorphism profile equality is proved by finite mixtures.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Palette KGraph WeightedKernel Filter
open scoped BigOperators unitInterval

attribute [local instance] Classical.propDecidable

universe u v
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]

theorem ae_value_eq_binary_average (W : Hypergraphon k Ω)
    (ν : Fin k → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (b : Prop) [Decidable b]
    (hmean : (∫ x, W.value x ∂coordinateMeasureWith ν) = if b then 1 else 0) :
    ∀ᵐ x ∂coordinateMeasureWith ν, W.value x = if b then 1 else 0 := by
  have hi : Integrable W.value (coordinateMeasureWith ν) :=
    integrable_of_range_unit W.measurable_value (fun x => ⟨W.nonneg x, W.le_one x⟩)
  by_cases hb : b
  · simp only [ite_eq_left hb] at hmean ⊢
    have hz : (∫ x, 1 - W.value x ∂coordinateMeasureWith ν) = 0 := by
      rw [integral_sub (integrable_const _) hi, hmean]
      simp
    exact ((integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (W.le_one x))
      ((integrable_const _).sub hi)).mp hz).mono (fun _ h => (sub_eq_zero.mp h).symm)
  · simp only [ite_eq_right hb] at hmean ⊢
    exact (integral_eq_zero_iff_of_nonneg W.nonneg hi).mp hmean

theorem ae_homIntegrand_eq_template_test (W : Hypergraphon k Ω)
    (T : FiniteWeightedTemplate k) (ν : Fin T.classCount → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)]
    (hmean : ∀ f : Fin k → Fin T.classCount,
      W.averagedEdgeValue ν f = if f ∈ T.palette.tuples then 1 else 0)
    (G : KGraph k V) (f : V → Fin T.classCount) :
    ∀ᵐ x ∂coordinateMeasureWith (fun v => ν (f v)), W.homIntegrand G x =
      if f ∈ Palette.homFunctions G.toPalette T.palette then 1 else 0 := by
  have hedge (e : G.edges) : ∀ᵐ x ∂coordinateMeasureWith (fun v => ν (f v)),
      W.edgeValue ⟨e.val, G.uniform e.val e.property⟩ x =
        if f ∘ edgeEmbedding ⟨e.val, G.uniform e.val e.property⟩ ∈ T.palette.tuples
          then 1 else 0 := by
    let emb := edgeEmbedding (⟨e.val, G.uniform e.val e.property⟩ : EdgeSet k V)
    exact (measurePreserving_restrict_with (k := k) (fun v => ν (f v)) emb).quasiMeasurePreserving.ae
      (W.ae_value_eq_binary_average (fun a => ν (f (emb a))) _ (hmean (f ∘ emb)))
  filter_upwards [ae_all_iff.mpr hedge] with x hx
  change (∏ e : G.edges, W.edgeValue ⟨e.val, G.uniform e.val e.property⟩ x) = _
  simp_rw [hx]
  by_cases h : f ∈ Palette.homFunctions G.toPalette T.palette
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one (fun e _ => ite_eq_left ((T.homFunctions_iff_edges G f).mp h e))
  · rw [ite_eq_right h]
    have hn : ¬∀ e : G.edges,
        f ∘ edgeEmbedding ⟨e.val, G.uniform e.val e.property⟩ ∈ T.palette.tuples :=
      fun he => h ((T.homFunctions_iff_edges G f).mpr he)
    obtain ⟨e, he⟩ := not_forall.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)

theorem integral_homIntegrand_eq_template_test (W : Hypergraphon k Ω)
    (T : FiniteWeightedTemplate k) (ν : Fin T.classCount → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)]
    (hmean : ∀ f : Fin k → Fin T.classCount,
      W.averagedEdgeValue ν f = if f ∈ T.palette.tuples then 1 else 0)
    (G : KGraph k V) (f : V → Fin T.classCount) :
    (∫ x, W.homIntegrand G x ∂coordinateMeasureWith (fun v => ν (f v))) =
      if f ∈ Palette.homFunctions G.toPalette T.palette then 1 else 0 := by
  rw [integral_congr_ae (W.ae_homIntegrand_eq_template_test T ν hmean G f)]
  simp

theorem homDensity_eq_template_of_binary_averages (W : Hypergraphon k Ω)
    (T : FiniteWeightedTemplate k) (ν : Fin T.classCount → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] (μ : Measure Ω)
    (hmix : mixtureMeasure T.weight ν = μ)
    (hmean : ∀ f : Fin k → Fin T.classCount,
      W.averagedEdgeValue ν f = if f ∈ T.palette.tuples then 1 else 0)
    (G : KGraph k V) :
    W.homDensity μ G = Palette.homDensity G.toPalette T.palette T.weight := by
  rw [homDensity, ← hmix, integral_coordinateMeasure_mixtureMeasure T.weight
    (fun i => (T.positive i).le) ν (W.measurable_homIntegrand G)
    (fun x => ⟨W.homIntegrand_nonneg G x, W.homIntegrand_le_one G x⟩)]
  simp_rw [W.integral_homIntegrand_eq_template_test T ν hmean G]
  rw [Palette.homDensity_eq_mean]
  simp only [mean, piWeight, WeightedKernel.indicator]
  congr 2
  · exact Subsingleton.elim _ _
  · funext x
    congr 2

omit [Fintype V] [DecidableEq V] in
theorem homProfile_eq_template_of_binary_averages (W : Hypergraphon k Ω)
    (T : FiniteWeightedTemplate k) (ν : Fin T.classCount → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hmix : mixtureMeasure T.weight ν = μ)
    (hmean : ∀ f : Fin k → Fin T.classCount,
      W.averagedEdgeValue ν f = if f ∈ T.palette.tuples then 1 else 0) :
    W.homProfile μ = T.profile := by
  funext G
  apply Subtype.ext
  exact W.homDensity_eq_template_of_binary_averages T ν μ hmix hmean G.2

end SingletonTransfer.Structure.Hypergraphon
