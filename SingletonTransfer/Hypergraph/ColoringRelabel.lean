module

public import SingletonTransfer.Hypergraph.Relabel

/-! Linearity and monochromatic-edge obstructions are invariant under relabelling. -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w
variable {k : ℕ} {V : Type u} {W : Type v} {L : Type w}
  [DecidableEq V] [DecidableEq W]

theorem relabel_linear (G : KGraph k V) (E : V ≃ W)
    (hG : ∀ a ∈ G.edges, ∀ b ∈ G.edges, a ≠ b → (a ∩ b).card ≤ 1) :
    ∀ a ∈ (G.relabel E).edges, ∀ b ∈ (G.relabel E).edges,
      a ≠ b → (a ∩ b).card ≤ 1 := by
  intro a ha b hb hab
  change a ∈ G.edges.image (fun t => t.image E) at ha
  change b ∈ G.edges.image (fun t => t.image E) at hb
  obtain ⟨a0,ha0,hea⟩ := (Finset.mem_image (f := fun t : Finset V => t.image E) (s := G.edges)).mp ha
  obtain ⟨b0,hb0,heb⟩ := (Finset.mem_image (f := fun t : Finset V => t.image E) (s := G.edges)).mp hb
  subst a
  subst b
  rw [← Finset.image_inter _ _ E.injective, Finset.card_image_of_injective _ E.injective]
  exact hG a0 ha0 b0 hb0 (fun h => hab (congrArg (fun x : Finset V => x.image E) h))

omit [DecidableEq V] in
theorem relabel_monochromatic (G : KGraph k V) (E : V ≃ W)
    (hG : ∀ σ : V → L, ∃ a ∈ G.edges, ∃ l, ∀ v ∈ a, σ v = l)
    (σ : W → L) :
    ∃ a ∈ (G.relabel E).edges, ∃ l, ∀ v ∈ a, σ v = l := by
  obtain ⟨a,ha,l,hl⟩ := hG (σ ∘ E)
  refine ⟨a.image E, Finset.mem_image.mpr ⟨a,ha,rfl⟩,l,?_⟩
  intro v hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  exact hl w hw

end SingletonTransfer.KGraph
