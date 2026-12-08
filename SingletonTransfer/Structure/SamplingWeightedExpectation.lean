module

public import SingletonTransfer.Structure.SamplingMixture
public import SingletonTransfer.Structure.SamplingFreeKernel
public import SingletonTransfer.Palette.SharpCollision

/-!
# Weighted first moments for independent nonidentical vertex laws

The finite sample uses each label only once. A fresh draw from the mixture
uses independent coordinates at repeated labels. Their expectations agree
on injective label maps; the discrepancy is exactly the colliding maps.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling WeightedKernel Filter
open scoped ENNReal BigOperators

universe u v
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

/-- Independent edge positions use the law assigned to each chosen label,
even when two label choices are equal. -/
def averagedEdgeValue (W : Hypergraphon k Ω) (ν : V → Measure Ω) (f : Fin k → V) : ℝ :=
  ∫ x, W.value x ∂coordinateMeasureWith (fun i => ν (f i))

omit [Fintype V] [DecidableEq V] in
theorem averagedEdgeValue_range (W : Hypergraphon k Ω) (ν : V → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] (f : Fin k → V) :
    0 ≤ W.averagedEdgeValue ν f ∧ W.averagedEdgeValue ν f ≤ 1 := by
  refine ⟨integral_nonneg W.nonneg, ?_⟩
  have hi := integrable_of_range_unit W.measurable_value (fun x => ⟨W.nonneg x, W.le_one x⟩)
    (μ := coordinateMeasureWith (fun i => ν (f i)))
  simpa only [averagedEdgeValue, integral_const, probReal_univ, one_smul] using
    integral_mono hi (integrable_const (1 : ℝ)) W.le_one

omit [DecidableEq V] in
/-- The ordinary density under the mixture law averages all independent
label choices, without imposing injectivity. -/
theorem edgeDensity_mixtureMeasure (W : Hypergraphon k Ω)
    (weights : V → ℝ) (hw : Palette.IsProbabilityWeight weights)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    W.edgeDensity (mixtureMeasure weights ν) =
      mean (piWeight fun _ : Fin k => weights) (W.averagedEdgeValue ν) := by
  let _ := mixtureMeasure_probability weights hw ν
  let aux := Measure.pi (fun _ : AuxFace k (Fin k) => (volume : Measure unitInterval))
  let g : (Fin k → Ω) → ℝ := fun x => ∫ a, W.value (x, a) ∂aux
  have hgm : Measurable g := W.measurable_value.stronglyMeasurable.integral_prod_right'.measurable
  have hg (x : Fin k → Ω) : 0 ≤ g x ∧ g x ≤ 1 := by
    refine ⟨integral_nonneg (fun _ => W.nonneg _), ?_⟩
    have hi : Integrable (fun a => W.value (x, a)) aux :=
      integrable_of_range_unit (W.measurable_value.comp measurable_prodMk_left)
        (fun a => ⟨W.nonneg (x, a), W.le_one (x, a)⟩)
    simpa only [g, integral_const, probReal_univ, one_smul] using
      integral_mono hi (integrable_const (1 : ℝ)) (fun _ => W.le_one _)
  have hi (laws : Fin k → Measure Ω) [∀ i, IsProbabilityMeasure (laws i)] :
      Integrable W.value (coordinateMeasureWith laws) :=
    integrable_of_range_unit W.measurable_value (fun x => ⟨W.nonneg x, W.le_one x⟩)
  calc
    W.edgeDensity (mixtureMeasure weights ν) =
        ∫ x, g x ∂Measure.pi (fun _ : Fin k => mixtureMeasure weights ν) :=
      integral_prod _ (hi (fun _ => mixtureMeasure weights ν))
    _ = mean (piWeight fun _ : Fin k => weights)
        (fun f => ∫ x, g x ∂Measure.pi (fun i => ν (f i))) :=
      (integral_pi_mixtureMeasure weights hw.1 ν hgm hg).trans (mean_instances _ _ _ _)
    _ = mean (piWeight fun _ : Fin k => weights) (W.averagedEdgeValue ν) := by
      congr 1
      funext f
      exact (integral_prod _ (hi (fun i => ν (f i)))).symm

theorem homFunctions_edgeGraph_general (G : KGraph k V) :
    Palette.homFunctions (edgeGraph k).toPalette G.toPalette = G.toPalette.tuples := by
  ext f
  rw [Palette.mem_homFunctions]
  constructor
  · intro hf
    have hid : (id : Fin k → Fin k) ∈ (edgeGraph k).toPalette.tuples := by
      simp [KGraph.mem_toPalette, edgeGraph, KGraph.tupleEdge]
    simpa only [Function.comp_id] using hf id hid
  · intro hf t ht
    have ht' : KGraph.tupleEdge t = Finset.univ := by
      simpa only [KGraph.mem_toPalette, edgeGraph, Finset.mem_singleton] using ht
    rw [KGraph.mem_toPalette, KGraph.tupleEdge_comp, ht']
    exact KGraph.mem_toPalette.mp hf

theorem weightedValue_sample_eq_mean (W : Hypergraphon k Ω) (weights : V → ℝ)
    (x : SampleSpace k V Ω) :
    Palette.weightedValue (W.sampleGraph x).toPalette weights =
      mean (piWeight fun _ : Fin k => weights)
        (fun f => W.homMapIndicator (edgeGraph k) f x) := by
  have hh : Palette.homDensity (edgeGraph k).toPalette (W.sampleGraph x).toPalette weights =
      Palette.weightedValue (W.sampleGraph x).toPalette weights := by
    change mass _ (Palette.homFunctions _ _) = _
    rw [homFunctions_edgeGraph_general]
    rfl
  rw [← hh, Palette.homDensity_eq_mean]
  simp_rw [homMapIndicator_eq_palette_indicator]
  exact mean_instances _ _ _ _

theorem measurable_weightedValue_sample (W : Hypergraphon k Ω) (weights : V → ℝ) :
    Measurable (fun x : SampleSpace k V Ω => Palette.weightedValue (W.sampleGraph x).toPalette weights) := by
  simp_rw [weightedValue_sample_eq_mean, mean]
  exact Finset.measurable_sum _ (fun f _ => measurable_const.mul
    (W.measurable_homMapIndicator (edgeGraph k) f))

theorem integrable_weightedValue_sample_with (W : Hypergraphon k Ω) (weights : V → ℝ)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    Integrable (fun x : SampleSpace k V Ω => Palette.weightedValue (W.sampleGraph x).toPalette weights)
      (sampleMeasureWith ν) := by
  simp_rw [weightedValue_sample_eq_mean, mean]
  exact integrable_finsetSum _ (fun f _ =>
    (W.integrable_homMapIndicator_with (edgeGraph k) f ν).const_mul _)

theorem homMapIndicator_edge_noninjective (W : Hypergraphon k Ω) {f : Fin k → V}
    (hf : ¬Function.Injective f) (x : SampleSpace k V Ω) :
    W.homMapIndicator (edgeGraph k) f x = 0 := by
  have hnot : ¬∀ e ∈ (edgeGraph k).edges, e.image f ∈ (W.sampleGraph x).edges := by
    intro h
    have he := h Finset.univ (Finset.mem_singleton_self _)
    exact hf (KGraph.injective_of_tupleEdge_card ((W.sampleGraph x).uniform _ he))
  rw [homMapIndicator_eq, ite_eq_right hnot]

theorem integral_homMapIndicator_edge_with (W : Hypergraphon k Ω)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (f : Fin k → V) :
    (∫ x, W.homMapIndicator (edgeGraph k) f x ∂sampleMeasureWith ν) =
      if Function.Injective f then W.averagedEdgeValue ν f else 0 := by
  by_cases hf : Function.Injective f
  · rw [ite_eq_left hf, sampleMeasureWith,
      integral_prod _ (W.integrable_homMapIndicator_with (edgeGraph k) f ν)]
    let e : Fin k ↪ V := ⟨f, hf⟩
    change (∫ x, ∫ coins, W.homMapIndicator (edgeGraph k) e (x, coins)
      ∂Measure.pi (fun _ : EdgeSet k V => (volume : Measure unitInterval))
        ∂coordinateMeasureWith ν) = _
    simp_rw [integral_homMapIndicator_coins, homIntegrand_edgeGraph]
    exact integral_restrict_with ν e W.measurable_value
  · rw [ite_eq_right hf]
    simp_rw [W.homMapIndicator_edge_noninjective hf]
    exact integral_zero _ _

/-- Exact first moment of the genuinely sampled weighted edge density. -/
theorem integral_weightedValue_sample_with (W : Hypergraphon k Ω)
    (weights : V → ℝ) (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    (∫ x, Palette.weightedValue (W.sampleGraph x).toPalette weights ∂sampleMeasureWith ν) =
      mean (piWeight fun _ : Fin k => weights)
        (fun f => if Function.Injective f then W.averagedEdgeValue ν f else 0) := by
  simp_rw [weightedValue_sample_eq_mean, mean]
  rw [integral_finsetSum _ (fun f _ =>
    (W.integrable_homMapIndicator_with (edgeGraph k) f ν).const_mul _)]
  simp_rw [integral_const_mul, integral_homMapIndicator_edge_with]

end SingletonTransfer.Structure.Hypergraphon
