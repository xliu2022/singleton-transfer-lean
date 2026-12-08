module

public import SingletonTransfer.Structure.HypergraphonKernel
public import Mathlib.Data.Fin.VecNotation

/-! # Symmetry of the genuine pair-completion integral -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Function
open scoped unitInterval

universe u
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

/-- Exchange the first two labels, including every shared higher coordinate. -/
def firstPairSwap (n : ℕ) : Equiv.Perm (Fin (n+2)) := Equiv.swap 0 1

/-- The completion coordinates are relabelled while their remaining vertices stay fixed. -/
def pairCompletionSwap : PairCompletion n Ω ≃ᵐ PairCompletion n Ω :=
  (MeasurableEquiv.refl (Fin n → Ω)).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : AuxFace (n+2) (Fin (n+2)) => I)
      (auxEquiv (firstPairSwap n)).symm)

theorem pairCompletionSwap_apply (z : PairCompletion n Ω) :
    pairCompletionSwap z =
      (z.1, fun s => z.2 (mapAuxFace (firstPairSwap n).toEmbedding s)) := by
  apply Prod.ext
  · rfl
  · funext s
    change (Equiv.piCongrLeft (fun _ : AuxFace (n+2) (Fin (n+2)) => I)
      (auxEquiv (firstPairSwap n)).symm) z.2 s = _
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl

theorem measurePreserving_pairCompletionSwap (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (pairCompletionSwap (n := n) (Ω := Ω))
      (pairCompletionMeasure μ) (pairCompletionMeasure μ) :=
  (MeasurePreserving.id (Measure.pi (fun _ : Fin n => μ))).prod
    (measurePreserving_piCongrLeft
      (fun _ : AuxFace (n+2) (Fin (n+2)) => (volume : Measure I))
      (auxEquiv (firstPairSwap n)).symm)

theorem restrict_firstPairSwap_pairCoordinates (x y : Ω) (z : PairCompletion n Ω) :
    restrict (firstPairSwap n).toEmbedding (pairCoordinates x y z) =
      pairCoordinates y x (pairCompletionSwap z) := by
  rw [pairCompletionSwap_apply]
  apply Prod.ext
  · change (Fin.cons x (Fin.cons y z.1) ∘ Equiv.swap 0 1) = Fin.cons y (Fin.cons x z.1)
    exact Matrix.cons_cons_comp_swap_zero_one x y z.1
  · rfl

/-- Pointwise symmetry holds for the chosen actual integral, without replacing the kernel
by an independently postulated symmetric representative. -/
theorem pairKernel_symm (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x y : Ω) : W.pairKernel μ x y = W.pairKernel μ y x := by
  have he (z : PairCompletion n Ω) :
      W.value (pairCoordinates x y z) = W.value (pairCoordinates y x (pairCompletionSwap z)) := by
    rw [← restrict_firstPairSwap_pairCoordinates]
    exact (W.symmetric (firstPairSwap n) _).symm
  unfold pairKernel
  simp_rw [he]
  exact (measurePreserving_pairCompletionSwap μ).integral_comp'
    (fun z : PairCompletion n Ω => W.value (pairCoordinates y x z))

end SingletonTransfer.Structure.Hypergraphon
