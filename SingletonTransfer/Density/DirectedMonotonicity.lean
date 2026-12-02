module

public import SingletonTransfer.Density.Directed

/-! Actual embedding monotonicity and invariance under bijective vertex relabelling. -/

@[expose] public section

namespace SingletonTransfer.DirectedDensity

open Palette

universe u v w z
variable {ι : Type u} {C : ι → Type v} {J : Type w} {D : J → Type z}

theorem density_le_of_embeddings (F : ∀ i, Palette 3 (C i)) (B : ∀ j, Palette 3 (D j))
    (hF : ∀ i, (F i).tuples.Nonempty)
    (hmap : ∀ j, ∃ i, Nonempty (Embedding (F i) (B j))) : density F ≤ density B := by
  apply density_le hF
  intro d hd
  apply le_density
  refine ⟨hd.1,hd.2.1,?_⟩
  intro N
  obtain ⟨n,hn,G,hR,hfree,hG⟩ := hd.2.2 N
  refine ⟨n,hn,G,hR,?_,hG⟩
  rintro j ⟨e⟩
  obtain ⟨i,⟨f⟩⟩ := hmap j
  exact hfree i ⟨e.comp f⟩

theorem density_image {D : ι → Type w} [∀ i, DecidableEq (D i)]
    (F : ∀ i, Palette 3 (C i)) (hF : ∀ i, (F i).tuples.Nonempty)
    (e : ∀ i, C i ≃ D i) : density (fun i => (F i).image (e i)) = density F := by
  have hI (i : ι) : ((F i).image (e i)).tuples.Nonempty := (hF i).image _
  apply le_antisymm
  · exact density_le_of_embeddings _ F hI
      (fun i => ⟨i,⟨imageEquivInverseEmbedding (F i) (e i)⟩⟩)
  · exact density_le_of_embeddings F _ hF
      (fun i => ⟨i,⟨imageEquivEmbedding (F i) (e i)⟩⟩)

end SingletonTransfer.DirectedDensity
