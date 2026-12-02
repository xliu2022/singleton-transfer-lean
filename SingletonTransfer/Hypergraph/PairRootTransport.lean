module

public import SingletonTransfer.Hypergraph.PairRootLabels

/-! All-face data copies and monochromatic roots transport along the actual vertex maps. -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w z x
variable {k q : ℕ} {V : Type u} {W : Type v} {U : Type w}

theorem AllFaceDataCopy.precomp [DecidableEq W] [DecidableEq U]
    {F : KGraph k V} {G : KGraph k W} {H : KGraph k U}
    {ρ : Face (k-1) U → Option (Fin q)} (h : AllFaceDataCopy G H ρ)
    (g : Embedding F G) : AllFaceDataCopy F H ρ := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f.comp g,?_⟩
  intro s
  have hcomp : (⟨g,g.injective⟩ : V ↪ W).trans ⟨f,f.injective⟩ =
      (⟨f.comp g,(f.comp g).injective⟩ : V ↪ U) := by
    apply Function.Embedding.ext
    intro x
    rfl
  simpa only [Face.map_comp,hcomp] using hf (Face.map ⟨g,g.injective⟩ s)

theorem AllFaceDataCopy.of_relabel [DecidableEq W] [DecidableEq U]
    {F : KGraph k V} {H : KGraph k U} {ρ : Face (k-1) U → Option (Fin q)}
    (e : V ≃ W) (h : AllFaceDataCopy (F.relabel e) H ρ) : AllFaceDataCopy F H ρ :=
  h.precomp (F.relabelEmbedding e)

theorem AllFaceDataCopy.map [DecidableEq W] [DecidableEq U]
    {F : KGraph k V} {G : KGraph k W} {H : KGraph k U}
    {ρ : Face (k-1) W → Option (Fin q)} {σ : Face (k-1) U → Option (Fin q)}
    (h : AllFaceDataCopy F G ρ) (g : Embedding G H)
    (hg : ∀ s, σ (Face.map ⟨g,g.injective⟩ s) = ρ s) : AllFaceDataCopy F H σ := by
  obtain ⟨f,hf⟩ := h
  refine ⟨g.comp f,?_⟩
  intro s
  have hh := (hg (Face.map ⟨f,f.injective⟩ s)).trans (hf s)
  have hcomp : (⟨f,f.injective⟩ : V ↪ W).trans ⟨g,g.injective⟩ =
      (⟨g.comp f,(g.comp f).injective⟩ : V ↪ U) := by
    apply Function.Embedding.ext
    intro x
    rfl
  simpa only [Face.map_comp,hcomp] using hh

theorem MonochromaticRoot.relabel [DecidableEq V] [DecidableEq W]
    {H : KGraph k V} (e : V ≃ W) (ρ : Face (k-1) W → Option (Fin q))
    (h : MonochromaticRoot H (ρ ∘ Face.map e.toEmbedding)) :
    MonochromaticRoot (H.relabel e) ρ := by
  obtain ⟨a,ha,r,hr⟩ := h
  refine ⟨a.image e,(mem_edges_relabel H e a).mpr ha,r,?_⟩
  intro s hs
  let t := Face.map e.symm.toEmbedding s
  have ht : t.val ⊆ a := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hs hw)
    simpa only [Equiv.coe_toEmbedding,← he,Equiv.symm_apply_apply] using hx
  have heq : Face.map e.toEmbedding t = s := by
    apply Subtype.ext
    simp only [t,Face.map_val,Finset.map_eq_image,Finset.image_image,
      Equiv.coe_toEmbedding,Equiv.apply_symm_apply,Function.comp_def]
    exact Finset.image_id
  have hh := hr t ht
  change ρ (Face.map e.toEmbedding t) = some r at hh
  rwa [heq] at hh

variable {ι : Type z} {C : ι → Type x}

theorem fullPairRootDichotomy.relabel [DecidableEq V] [DecidableEq W]
    {F : ∀ i, KGraph k (C i)} {H : KGraph k V}
    (h : fullPairRootDichotomy F H q) (e : V ≃ W) :
    fullPairRootDichotomy F (H.relabel e) q := by
  intro ρ
  rcases h (ρ ∘ Face.map e.toEmbedding) with hm | ⟨i,hi⟩
  · exact Or.inl (hm.relabel e ρ)
  · exact Or.inr ⟨i,hi.map (H.relabelEmbedding e) (fun _ => rfl)⟩

end SingletonTransfer.KGraph
