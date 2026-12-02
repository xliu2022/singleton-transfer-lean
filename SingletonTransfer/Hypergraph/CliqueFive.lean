module

public import SingletonTransfer.Palette.FaceFamily

/-! The complete three-uniform hypergraph on five actual vertices. -/

@[expose] public section

namespace SingletonTransfer.KGraph

def cliqueFive : KGraph 3 (Fin 5) where
  edges := Finset.univ.powersetCard 3
  uniform := by intro e he; exact (Finset.mem_powersetCard.mp he).2

@[simp] theorem mem_cliqueFive (e : Finset (Fin 5)) :
    e ∈ cliqueFive.edges ↔ e.card = 3 := by
  simp only [cliqueFive, Finset.mem_powersetCard, Finset.subset_univ, true_and]

theorem cliqueFive_edges_nonempty : cliqueFive.edges.Nonempty := by
  exact ⟨{0,1,2}, (mem_cliqueFive _).mpr (by decide)⟩

@[simp] theorem cliqueFive_edges_card : cliqueFive.edges.card = 10 := by
  change (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).card = 10
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

@[simp] theorem cliqueFive_relabel (e : Fin 5 ≃ Fin 5) :
    cliqueFive.relabel e = cliqueFive := by
  apply KGraph.ext
  ext s
  constructor
  · intro hs
    exact (mem_cliqueFive s).mpr ((cliqueFive.relabel e).uniform s hs)
  · intro hs
    have ht : s.image e.symm ∈ cliqueFive.edges := by
      rw [mem_cliqueFive, Finset.card_image_of_injective _ e.symm.injective]
      exact (mem_cliqueFive s).mp hs
    have himage : (s.image e.symm).image e = s := by
      simp only [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
    rw [← himage]
    exact (mem_edges_relabel cliqueFive e _).mpr ht

end SingletonTransfer.KGraph
