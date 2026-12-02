module

public import SingletonTransfer.Palette.FaceFamily

/-! Every finite graph embedding factors through one explicitly enumerated source order. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

universe u v
variable {k : ℕ} {V : Type u} {W : Type v} [Fintype V] [DecidableEq V] [LinearOrder W]

omit [DecidableEq V] in
theorem Embedding.exists_ordered_relabel {F : KGraph k V} {G : KGraph k W}
    (f : Embedding F G) :
    ∃ e : V ≃ Fin (Fintype.card V), ∃ g : Fin (Fintype.card V) ↪o W,
      (∀ v, g (e v) = f v) ∧ ∀ s ∈ (F.relabel e).edges, s.image g ∈ G.edges := by
  let h : V ↪ W := ⟨f,f.injective⟩
  let S : Finset W := Finset.univ.map h
  have hS : S.card = Fintype.card V := by simp only [S,Finset.card_map,Finset.card_univ]
  let f₀ : V → S := fun v => ⟨h v,Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩
  have hf₀ : Function.Bijective f₀ := by
    constructor
    · intro v w hvw
      exact h.injective (congrArg Subtype.val hvw)
    · intro w
      obtain ⟨v,_,hv⟩ := Finset.mem_map.mp w.property
      exact ⟨v,Subtype.ext hv⟩
  let e₀ : V ≃ S := Equiv.ofBijective f₀ hf₀
  let e : V ≃ Fin (Fintype.card V) := e₀.trans (S.orderIsoOfFin hS).symm.toEquiv
  let g := S.orderEmbOfFin hS
  have hfactor (v : V) : g (e v) = f v :=
    congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply (e₀ v))
  refine ⟨e,g,hfactor,?_⟩
  intro s hs
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
  have he : g ∘ e = fun v => f v := funext hfactor
  rw [Finset.image_image,he]
  exact f.map_edge t ht

end SingletonTransfer.KGraph
