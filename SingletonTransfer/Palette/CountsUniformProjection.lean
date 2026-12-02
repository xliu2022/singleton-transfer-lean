module

public import SingletonTransfer.Palette.UniformCoordinateCapacity
public import SingletonTransfer.Weighted.AlignedSampling

/-! An exact uniform list realizing prescribed rational color multiplicities. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel

universe u v w
attribute [local instance] Classical.propDecidable

theorem pushWeight_comp {A : Type u} {B : Type v} {C : Type w}
    [Fintype A] [Fintype B] [Fintype C] (g : B → C) (f : A → B) (μ : A → ℝ) :
    pushWeight (g ∘ f) μ = pushWeight g (pushWeight f μ) := by
  classical
  funext c
  let h : C → ℝ := fun z => if z = c then 1 else 0
  have he : mean (pushWeight (g ∘ f) μ) h = mean (pushWeight g (pushWeight f μ)) h := by
    rw [mean_pushWeight,mean_pushWeight,mean_pushWeight]
    rfl
  simpa [mean,h] using he

variable {V : Type u} [Fintype V]

def countsProjection (n : V → ℕ) : Fin (Fintype.card (Σ x, Fin (n x))) → V :=
  Sigma.fst ∘ (Fintype.equivFin (Σ x, Fin (n x))).symm

theorem pushWeight_countsProjection_uniform (n : V → ℕ) :
    pushWeight (countsProjection n) (uniformFinWeight (Fintype.card (Σ x, Fin (n x)))) =
      fun x => (n x : ℝ)/(∑ y, n y : ℕ) := by
  classical
  unfold countsProjection
  rw [pushWeight_comp]
  have he : pushWeight (Fintype.equivFin (Σ x, Fin (n x))).symm
      (uniformFinWeight (Fintype.card (Σ x, Fin (n x)))) = uniformCountsWeight n := by
    change pushWeight (Fintype.equivFin (Σ x, Fin (n x))).symm
      (fun _ => 1/(Fintype.card (Σ x, Fin (n x)) : ℝ)) =
        fun _ => (1 : ℝ)/(∑ x, n x : ℕ)
    simpa only [Fintype.card_fin,Fintype.card_sigma] using
      pushWeight_equiv_uniform (Fintype.equivFin (Σ x, Fin (n x))).symm
  rw [he,pushWeight_uniformCountsWeight]

end SingletonTransfer.Palette
