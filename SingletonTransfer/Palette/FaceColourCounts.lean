module

public import SingletonTransfer.Palette.CopyCounts
public import SingletonTransfer.Palette.FaceColouring
public import SingletonTransfer.Weighted.SetSections
public import SingletonTransfer.Weighted.FiniteMeanInstances

/-! The probability of a specified ordered graph copy is its full face-palette homomorphism density. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel

universe u v w
variable {k : ℕ} {V : Type u} {W : Type v} {C : Type w}
  [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W] [Fintype C] [DecidableEq C]

def orderedColourEvent (F : KGraph k V) (P : Palette k C) (f : V ↪o W) :
    Finset (Face (k-1) W → C) :=
  Finset.univ.filter fun χ => χ ∘ Face.map f.toEmbedding ∈ homFunctions F.facePalette P

@[simp] theorem mem_orderedColourEvent (F : KGraph k V) (P : Palette k C) (f : V ↪o W)
    (χ : Face (k-1) W → C) :
    χ ∈ orderedColourEvent F P f ↔ χ ∘ Face.map f.toEmbedding ∈ homFunctions F.facePalette P := by
  simp only [orderedColourEvent,Finset.mem_filter,Finset.mem_univ,true_and]

theorem orderedColourEvent_mass (F : KGraph k V) (P : Palette k C) (f : V ↪o W)
    {μ : C → ℝ} (hμ : IsProbabilityWeight μ) :
    mass (piWeight (fun _ : Face (k-1) W => μ)) (orderedColourEvent F P f) =
      homDensity F.facePalette P μ := by
  rw [← mean_indicator,homDensity_eq_mean]
  have he : indicator (orderedColourEvent F P f) =
      fun χ => indicator (homFunctions F.facePalette P) (χ ∘ Face.map f.toEmbedding) := by
    funext χ
    simp only [indicator,mem_orderedColourEvent]
    split_ifs <;> rfl
  rw [he]
  exact (mean_restrict_injective (fun _ : Face (k-1) W => μ) (fun _ => hμ)
    (Face.map f.toEmbedding) (Face.map f.toEmbedding).injective
    (indicator (homFunctions F.facePalette P))).trans (mean_instances _ _ _ _)

theorem mem_orderedColourEvent_of_map (F : KGraph k V) (P : Palette k C) (f : V ↪o W)
    (χ : Face (k-1) W → C)
    (hmap : ∀ e ∈ F.edges, e.image f ∈ (P.graphOfFaceColours χ).edges) :
    χ ∈ orderedColourEvent F P f := by
  rw [mem_orderedColourEvent,mem_homFunctions]
  intro t ht
  exact ((P.graphOfFaceColours_colouring χ).pullbackOrderEmbedding f hmap).map_tuple t ht

end SingletonTransfer.Palette
