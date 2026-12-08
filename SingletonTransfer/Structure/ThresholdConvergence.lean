module

public import SingletonTransfer.Structure.CompactMoments
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Threshold tests for convergent joint laws

The mapping theorem is proved from closed-set inequalities, with continuity
required only almost everywhere under the limiting measure. The finite-cube
threshold theorem therefore applies whenever its threshold hyperplanes have
zero limiting mass; the positive pair gap is an explicit sufficient condition.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open MeasureTheory Filter Set
open scoped Topology BigOperators unitInterval

attribute [local instance] Classical.propDecidable

section Mapping

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [TopologicalSpace Y]
  [OpensMeasurableSpace X] [OpensMeasurableSpace Y] [HasOuterApproxClosed X]

/-- The continuous mapping theorem with an almost-everywhere continuity hypothesis. -/
theorem tendsto_probabilityMeasure_map_of_ae_continuousAt
    {μn : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μn atTop (nhds μ)) {f : X → Y} (hf : Measurable f)
    (hcont : ∀ᵐ x ∂(μ : Measure X), ContinuousAt f x) :
    Tendsto (fun j => (μn j).map f) atTop (nhds (μ.map f)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro A hA
  have hcl : closure (f ⁻¹' A) =ᵐ[(μ : Measure X)] f ⁻¹' A := by
    filter_upwards [hcont] with x hx
    apply propext
    constructor
    · intro hxc
      change f x ∈ A
      have him := mem_closure_image hx hxc
      have hin := closure_mono (image_preimage_subset f A) him
      simpa only [hA.closure_eq] using hin
    · intro hxf
      exact subset_closure (s := f ⁻¹' A) hxf
  have hmono : (fun j => (μn j : Measure X) (f ⁻¹' A)) ≤
      (fun j => (μn j : Measure X) (closure (f ⁻¹' A))) :=
    fun _ => measure_mono subset_closure
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ
    (isClosed_closure (s := f ⁻¹' A))
  calc
    _ = limsup (fun j => (μn j : Measure X) (f ⁻¹' A)) atTop := by
      congr 1
      funext j
      exact (μn j).map_apply' hf.aemeasurable hA.measurableSet
    _ ≤ limsup (fun j => (μn j : Measure X) (closure (f ⁻¹' A))) atTop :=
      limsup_le_limsup (Eventually.of_forall hmono)
    _ ≤ (μ : Measure X) (closure (f ⁻¹' A)) := hlim
    _ = (μ : Measure X) (f ⁻¹' A) := measure_congr hcl
    _ = (μ.map f : Measure Y) A := (μ.map_apply' hf.aemeasurable hA.measurableSet).symm

end Mapping

namespace CompactMoments

universe u
variable {ι : Type u} [Fintype ι]

def threshold (S : Finset ι) (a : ℝ) (x : Cube ι) : Cube ι := fun i =>
  if i ∈ S then if (x i : ℝ) < a then 1 else 0 else x i

omit [Fintype ι] in
theorem measurable_threshold (S : Finset ι) (a : ℝ) : Measurable (threshold S a) := by
  classical
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ S
  · simp only [threshold, ite_eq_left hi]
    exact Measurable.ite (measurableSet_lt
      ((measurable_pi_apply i : Measurable (fun x : Cube ι => x i)).subtype_val) measurable_const)
      measurable_const measurable_const
  · simpa only [threshold, ite_eq_right hi] using measurable_pi_apply i

omit [Fintype ι] in
theorem continuousAt_threshold (S : Finset ι) (a : ℝ) (x : Cube ι)
    (hx : ∀ i ∈ S, (x i : ℝ) ≠ a) : ContinuousAt (threshold S a) x := by
  classical
  apply continuousAt_pi.mpr
  intro i
  by_cases hi : i ∈ S
  · rcases lt_or_gt_of_ne (hx i hi) with hlt | hgt
    · have he : (fun y : Cube ι => threshold S a y i) =ᶠ[nhds x] fun _ => (1 : I) := by
        filter_upwards [(coordinate i).continuous.continuousAt.eventually (gt_mem_nhds hlt)] with y hy
        change (y i : ℝ) < a at hy
        simp only [threshold, ite_eq_left hi, ite_eq_left hy]
      exact continuousAt_const.congr_of_eventuallyEq he
    · have he : (fun y : Cube ι => threshold S a y i) =ᶠ[nhds x] fun _ => (0 : I) := by
        filter_upwards [(coordinate i).continuous.continuousAt.eventually (lt_mem_nhds hgt)] with y hy
        change a < (y i : ℝ) at hy
        simp only [threshold, ite_eq_left hi, ite_eq_right (not_lt.mpr hy.le)]
      exact continuousAt_const.congr_of_eventuallyEq he
  · simpa only [threshold, ite_eq_right hi] using (continuous_apply i).continuousAt

/-- The entire joint law still converges after thresholding any fixed selection
of coordinates, provided their threshold levels have no limiting atoms. -/
theorem tendsto_threshold_map
    {μn : ℕ → ProbabilityMeasure (Cube ι)} {μ : ProbabilityMeasure (Cube ι)}
    (hμ : Tendsto μn atTop (nhds μ)) (S : Finset ι) (a : ℝ)
    (hnoatom : ∀ᵐ x ∂(μ : Measure (Cube ι)), ∀ i ∈ S, (x i : ℝ) ≠ a) :
    Tendsto (fun j => (μn j).map (threshold S a)) atTop
      (nhds (μ.map (threshold S a))) := by
  exact tendsto_probabilityMeasure_map_of_ae_continuousAt hμ (measurable_threshold S a)
    (hnoatom.mono fun x hx => continuousAt_threshold S a x hx)

/-- The manuscript's gap `0` versus at least `κ` legitimizes the test `< κ/2`. -/
theorem tendsto_threshold_map_of_gap
    {μn : ℕ → ProbabilityMeasure (Cube ι)} {μ : ProbabilityMeasure (Cube ι)}
    (hμ : Tendsto μn atTop (nhds μ)) (S : Finset ι) {κ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ᵐ x ∂(μ : Measure (Cube ι)), ∀ i ∈ S, (x i : ℝ) = 0 ∨ κ ≤ (x i : ℝ)) :
    Tendsto (fun j => (μn j).map (threshold S (κ / 2))) atTop
      (nhds (μ.map (threshold S (κ / 2)))) := by
  apply tendsto_threshold_map hμ S (κ / 2)
  filter_upwards [hgap] with x hx
  intro i hi
  rcases hx i hi with hz | hp <;> linarith

end CompactMoments
end SingletonTransfer.Structure
