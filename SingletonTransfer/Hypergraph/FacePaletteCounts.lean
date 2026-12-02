module

public import SingletonTransfer.Palette.FaceColouring
public import SingletonTransfer.Palette.HomDensityProduct
public import SingletonTransfer.Weighted.FiniteMeanInstances

/-! Actual face-palette homomorphisms are the ordered edge constraints of the graph. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {V : Type u} {C : Type v} [Fintype V] [LinearOrder V] [Fintype C]

def edgeFacePositions (H : KGraph k V) (e : H.edges) : Fin k ↪ Face (k-1) V :=
  ⟨faceTuple e.val (H.uniform e.val e.property), faceTuple_injective _ _⟩

theorem indicator_facePaletteHom_eq_product (H : KGraph k V) (P : Palette k C)
    (χ : Face (k-1) V → C) :
    indicator (Palette.homFunctions H.facePalette P) χ =
      ∏ e : H.edges, indicator P.tuples (fun i => χ (H.edgeFacePositions e i)) := by
  classical
  by_cases hχ : χ ∈ Palette.homFunctions H.facePalette P
  · rw [indicator, ite_eq_left hχ]
    symm
    apply Finset.prod_eq_one
    intro e _
    exact ite_eq_left (Palette.mem_homFunctions.mp hχ _ (faceTuple_mem_facePalette H e.val e.property))
  · rw [indicator, ite_eq_right hχ]
    have hex : ∃ e : H.edges, (fun i => χ (H.edgeFacePositions e i)) ∉ P.tuples := by
      by_contra hn
      apply hχ
      apply Palette.mem_homFunctions.mpr
      intro t ht
      obtain ⟨e,rfl⟩ := mem_facePalette.mp ht
      exact not_not.mp (fun he => hn ⟨e,he⟩)
    obtain ⟨e,he⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)

theorem homDensity_facePalette_eq_reusedObservationCount
    (H : KGraph k V) (P : Palette k C) (μ : C → ℝ) :
    Palette.homDensity H.facePalette P μ =
      reusedObservationCount H.edgeFacePositions (fun _ => indicator P.tuples) (fun _ => μ) := by
  rw [Palette.homDensity_eq_mean, reusedObservationCount]
  have he : indicator (Palette.homFunctions H.facePalette P) =
      fun χ => ∏ e : H.edges, indicator P.tuples (fun i => χ (H.edgeFacePositions e i)) :=
    funext (indicator_facePaletteHom_eq_product H P)
  rw [he]
  exact mean_instances _ _ _ _

end SingletonTransfer.KGraph
