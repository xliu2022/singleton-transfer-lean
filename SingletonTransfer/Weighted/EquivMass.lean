module

public import SingletonTransfer.Weighted.IndependentMarginals

/-! Exact event masses under a bijective change of coordinate positions. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

universe u v w

theorem mass_equiv_comp
    {I : Type u} {J : Type v} {V : Type w}
    [Fintype I] [Fintype J] [Fintype V]
    (μ : I → V → ℝ) (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (e : J ≃ I) (S : Finset (I → V)) (T : Finset (J → V))
    (hmem : ∀ f, f ∈ S ↔ f ∘ e ∈ T) :
    mass (piWeight μ) S = mass (piWeight (fun j => μ (e j))) T := by
  classical
  rw [← mean_indicator, ← mean_indicator,
    ← mean_restrict_injective μ hμ e e.injective]
  congr 1
  funext f
  by_cases hf : f ∈ S
  · simp only [indicator, ite_eq_left hf, ite_eq_left ((hmem f).mp hf)]
  · have ht : f ∘ e ∉ T := fun h => hf ((hmem f).mpr h)
    simp only [indicator, ite_eq_right hf, ite_eq_right ht]

end SingletonTransfer.WeightedKernel
