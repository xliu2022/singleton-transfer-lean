module

public import SingletonTransfer.Density.DirectedMonotonicity

/-! Directed family density depends on the actual forbidden relations, not their labels. -/

@[expose] public section

namespace SingletonTransfer.DirectedDensity

open Palette

universe u v w
variable {ι : Type u} {C : ι → Type v} {J : Type w}

theorem density_reindex_surjective (F : ∀ i, Palette 3 (C i))
    (hF : ∀ i, (F i).tuples.Nonempty) (g : J → ι) (hg : Function.Surjective g) :
    density (fun j => F (g j)) = density F := by
  apply le_antisymm
  · apply density_le_of_embeddings _ F (fun j => hF (g j))
    intro i
    obtain ⟨j,rfl⟩ := hg i
    exact ⟨j,⟨Embedding.refl (F (g j))⟩⟩
  · exact density_le_of_embeddings F _ hF (fun j => ⟨g j,⟨Embedding.refl (F (g j))⟩⟩)

end SingletonTransfer.DirectedDensity
