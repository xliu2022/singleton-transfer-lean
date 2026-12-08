module

public import SingletonTransfer.Structure.CanonicalJoinShadowLimits
public import SingletonTransfer.Density.Ordinary

/-! # Shadow invariance under actual vertex relabeling -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

attribute [local instance] Classical.propDecidable

universe u v
variable {k : ℕ} {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]

/-- Vertex relabeling commutes with the genuine two-shadow construction. -/
theorem shadowTwo_relabel (G : KGraph k V) (e : V ≃ W) :
    (G.relabel e).shadowTwo = G.shadowTwo.relabel e := by
  apply KGraph.ext
  ext s
  have hs : s = (s.image e.symm).image e := by
    simp only [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
  rw [hs, mem_edges_relabel, mem_shadowTwo, mem_shadowTwo,
    Finset.card_image_of_injective _ e.injective]
  constructor
  · rintro ⟨hcard, t, ht, hsub⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨hcard, a, ha, (Finset.image_subset_image_iff e.injective).mp hsub⟩
  · rintro ⟨hcard, t, ht, hsub⟩
    exact ⟨hcard, t.image e, (mem_edges_relabel G e t).mpr ht, Finset.image_subset_image hsub⟩

@[simp] theorem shadowDensity_relabel [Fintype V] [Fintype W]
    (G : KGraph k V) (e : V ≃ W) : (G.relabel e).shadowDensity = G.shadowDensity := by
  rw [shadowDensity, shadowTwo_relabel, edgeDensity_relabel]
  rfl

end SingletonTransfer.KGraph
