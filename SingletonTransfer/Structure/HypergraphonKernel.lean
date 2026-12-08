module

public import SingletonTransfer.Structure.HypergraphonCoordinates

/-! # The actual conditional pair kernel of a general hypergraphon -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Function
open scoped BigOperators unitInterval

universe u
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

/-- All coordinates remaining after fixing the first two vertices. -/
abbrev PairCompletion (n : ℕ) (Ω : Type u) :=
  (Fin n → Ω) × (AuxFace (n+2) (Fin (n+2)) → I)

def pairCompletionMeasure (μ : Measure Ω) : Measure (PairCompletion n Ω) :=
  (Measure.pi (fun _ : Fin n => μ)).prod
    (Measure.pi (fun _ : AuxFace (n+2) (Fin (n+2)) => (volume : Measure I)))

instance pairCompletionMeasure_probability (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (pairCompletionMeasure (n := n) μ) := by
  unfold pairCompletionMeasure
  infer_instance

/-- Insert the two fixed vertices into their shared completion coordinates. -/
def pairCoordinates (x y : Ω) (z : PairCompletion n Ω) : Coordinates (n+2) (Fin (n+2)) Ω :=
  (Fin.cons x (Fin.cons y z.1), z.2)

@[fun_prop]
theorem measurable_finCons (m : ℕ) :
    Measurable (fun p : Ω × (Fin m → Ω) => (Fin.cons p.1 p.2 : Fin (m+1) → Ω)) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (measurable_fst : Measurable (fun p : Ω × (Fin m → Ω) => p.1))
  · simpa only [Fin.cons_succ, Function.comp_def] using
      ((measurable_pi_apply j).comp (measurable_snd : Measurable (fun p : Ω × (Fin m → Ω) => p.2)))

@[fun_prop]
theorem measurable_pairCoordinates : Measurable (fun p : (Ω × Ω) × PairCompletion n Ω =>
    pairCoordinates p.1.1 p.1.2 p.2) := by
  unfold pairCoordinates
  fun_prop

/-- Integrating the remaining independent coordinates gives the paper's `K_W`. -/
def pairKernel (W : Hypergraphon (n+2) Ω) (μ : Measure Ω) (x y : Ω) : ℝ :=
  ∫ z, W.value (pairCoordinates x y z) ∂pairCompletionMeasure μ

@[fun_prop]
theorem measurable_pairKernel (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Measurable (uncurry (W.pairKernel μ)) := by
  exact (W.measurable_value.comp measurable_pairCoordinates).stronglyMeasurable.integral_prod_right'.measurable

theorem pairKernel_nonneg (W : Hypergraphon (n+2) Ω) (μ : Measure Ω) (x y : Ω) :
    0 ≤ W.pairKernel μ x y := integral_nonneg fun _ => W.nonneg _

theorem integrable_pairCompletion (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x y : Ω) :
    Integrable (fun z => W.value (pairCoordinates x y z)) (pairCompletionMeasure μ) := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact ((W.measurable_value.comp measurable_pairCoordinates).comp
      ((show Measurable (fun _ : PairCompletion n Ω => (x, y)) from measurable_const).prodMk measurable_id)).aestronglyMeasurable
  · exact ae_of_all _ fun _ => by simpa [abs_of_nonneg (W.nonneg _)] using W.le_one _

theorem pairKernel_le_one (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x y : Ω) : W.pairKernel μ x y ≤ 1 := by
  have h := integral_mono (W.integrable_pairCompletion μ x y) (integrable_const (1 : ℝ))
    (fun z => W.le_one (pairCoordinates x y z))
  simpa [pairKernel] using h

/-- This is the completion-mean identity required by the zero-kernel decomposition. -/
theorem pairKernel_completion_mean (W : Hypergraphon (n+2) Ω) (μ : Measure Ω) :
    (fun p : Ω × Ω => ∫ z, W.value (pairCoordinates p.1 p.2 z) ∂pairCompletionMeasure μ) =
      uncurry (W.pairKernel μ) := rfl

end SingletonTransfer.Structure.Hypergraphon
