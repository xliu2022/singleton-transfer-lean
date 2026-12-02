module

public import SingletonTransfer.Palette.HigherFaceSampling

/-! # A coloured clique gives one literal complete profile graph -/

@[expose] public section

namespace SingletonTransfer.FacePalette

universe u v

variable {k T : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v}

theorem completeTuple_of_profile (P : FacePalette k A C) (p : Profile C)
    (t : Fin T → A) (ht : Function.Injective t)
    (hp : ∀ e : Face k A, e.val ⊆ KGraph.tupleEdge t → restrict C p e ∈ P.allowed e) :
    Palette.IsCompleteTuple (P.graphOfProfile p).toPalette t := by
  intro e
  let E : Face k A := ⟨KGraph.tupleEdge (t ∘ e), KGraph.tupleEdge_card _ (ht.comp e.injective)⟩
  have hsub : E.val ⊆ KGraph.tupleEdge t := by
    intro a ha
    obtain ⟨i, hi⟩ := KGraph.mem_tupleEdge.mp ha
    exact KGraph.mem_tupleEdge.mpr ⟨e i, hi⟩
  rw [KGraph.mem_toPalette]
  exact (P.mem_graphOfProfile p E).mpr (hp E hsub)

theorem exists_completeTuple_of_clique (P : FacePalette k A C)
    (t : Fin T → A) (ht : Function.Injective t) (hc : P.IsClique (KGraph.tupleEdge t)) :
    ∃ p : Profile C, Palette.IsCompleteTuple (P.graphOfProfile p).toPalette t := by
  obtain ⟨p, hp⟩ := hc
  exact ⟨p, P.completeTuple_of_profile p t ht hp⟩

theorem exists_graphOfProfile_edge [∀ J, Nonempty (C J)] (P : FacePalette k A C)
    {E : Finset A} (hE : E ∈ P.support.edges) :
    ∃ p : Profile C, E ∈ (P.graphOfProfile p).edges := by
  let e : Face k A := ⟨E, P.support.uniform E hE⟩
  obtain ⟨p, hp⟩ := (P.mem_support e).mp hE
  refine ⟨extend C e p, ?_⟩
  apply (P.mem_graphOfProfile _ e).mpr
  rw [restrict_extend]
  exact hp

end SingletonTransfer.FacePalette
