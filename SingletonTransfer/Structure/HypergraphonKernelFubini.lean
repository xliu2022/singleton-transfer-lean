module

public import SingletonTransfer.Structure.HypergraphonKernelSymmetry

/-! # The pair kernel is the genuine two-vertex marginal -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory
open scoped unitInterval

universe u
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

/-- Split the first two coordinates out of a finite vertex tuple. -/
def vertexPairEquiv : (Fin (n+2) → Ω) ≃ᵐ (Ω × Ω) × (Fin n → Ω) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => Ω) 0).trans
    ((MeasurableEquiv.refl Ω).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Ω) 0))).trans
    MeasurableEquiv.prodAssoc.symm

theorem measurePreserving_vertexPairEquiv (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (vertexPairEquiv (n := n) (Ω := Ω))
      (Measure.pi (fun _ : Fin (n+2) => μ))
      ((μ.prod μ).prod (Measure.pi (fun _ : Fin n => μ))) := by
  exact (measurePreserving_prodAssoc μ μ (Measure.pi (fun _ : Fin n => μ))).symm.comp
    (((MeasurePreserving.id μ).prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ) 0))

/-- The first pair and its independent completion form exactly the full edge-coordinate law. -/
def pairSplitEquiv : Coordinates (n+2) (Fin (n+2)) Ω ≃ᵐ (Ω × Ω) × PairCompletion n Ω :=
  (vertexPairEquiv.prodCongr
    (MeasurableEquiv.refl (AuxFace (n+2) (Fin (n+2)) → I))).trans
      MeasurableEquiv.prodAssoc

theorem measurePreserving_pairSplitEquiv (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (pairSplitEquiv (n := n) (Ω := Ω))
      (coordinateMeasure μ) ((μ.prod μ).prod (pairCompletionMeasure μ)) := by
  exact (measurePreserving_prodAssoc (μ.prod μ) (Measure.pi (fun _ : Fin n => μ))
    (Measure.pi (fun _ : AuxFace (n+2) (Fin (n+2)) => (volume : Measure I)))).comp
    ((measurePreserving_vertexPairEquiv μ).prod (MeasurePreserving.id _))

theorem pairSplitEquiv_symm_apply (p : (Ω × Ω) × PairCompletion n Ω) :
    pairSplitEquiv.symm p = pairCoordinates p.1.1 p.1.2 p.2 := by
  change ((Fin.insertNth (α := fun _ : Fin (n+2) => Ω) (0 : Fin (n+2)) p.1.1
    (Fin.insertNth (α := fun _ : Fin (n+1) => Ω) (0 : Fin (n+1)) p.1.2 p.2.1)), p.2.2) = _
  simp only [Fin.insertNth_zero]
  rfl

/-- Fubini identifies the average of the conditional pair kernel with edge density. -/
theorem integral_pairKernel (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    (∫ p : Ω × Ω, W.pairKernel μ p.1 p.2 ∂μ.prod μ) = W.edgeDensity μ := by
  have hint : Integrable W.value (coordinateMeasure μ) := by
    apply (integrable_const (1 : ℝ)).mono' W.measurable_value.aestronglyMeasurable
    exact ae_of_all _ fun x => by simpa [abs_of_nonneg (W.nonneg x)] using W.le_one x
  have hi := (measurePreserving_pairSplitEquiv μ).symm.integrable_comp_emb
    pairSplitEquiv.symm.measurableEmbedding |>.mpr hint
  have he := (measurePreserving_pairSplitEquiv μ).symm.integral_comp' W.value
  have hi' : Integrable (fun p => W.value (pairSplitEquiv.symm p))
      ((μ.prod μ).prod (pairCompletionMeasure (n := n) μ)) := hi
  rw [integral_prod _ hi'] at he
  simpa only [pairSplitEquiv_symm_apply, pairKernel, edgeDensity] using he

/-- Integrating against any test of the first two vertex coordinates gives the same answer
with the full kernel or with its actual conditional pair integral. -/
theorem integral_value_mul_pairTest (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω × Ω → ℝ)
    (hint : Integrable (fun x : Coordinates (n+2) (Fin (n+2)) Ω =>
      W.value x * F (x.1 0, x.1 1)) (coordinateMeasure μ)) :
    (∫ x : Coordinates (n+2) (Fin (n+2)) Ω,
      W.value x * F (x.1 0, x.1 1) ∂coordinateMeasure μ) =
      ∫ p : Ω × Ω, W.pairKernel μ p.1 p.2 * F p ∂μ.prod μ := by
  let f : Coordinates (n+2) (Fin (n+2)) Ω → ℝ :=
    fun x => W.value x * F (x.1 0, x.1 1)
  have hi : Integrable (fun p => f (pairSplitEquiv.symm p))
      ((μ.prod μ).prod (pairCompletionMeasure (n := n) μ)) :=
    (measurePreserving_pairSplitEquiv μ).symm.integrable_comp_emb
      pairSplitEquiv.symm.measurableEmbedding |>.mpr hint
  have he := (measurePreserving_pairSplitEquiv μ).symm.integral_comp' f
  rw [integral_prod _ hi] at he
  simpa only [f, pairSplitEquiv_symm_apply, pairCoordinates, Fin.cons_zero,
    Fin.cons_one, integral_mul_const, pairKernel, Prod.eta] using he.symm

end SingletonTransfer.Structure.Hypergraphon
