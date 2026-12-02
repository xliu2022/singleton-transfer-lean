module

public import SingletonTransfer.Hypergraph.PairRootLabels

/-! The full face-label dichotomy excludes directed join partitions in every vertex order. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

universe u v w
variable {k q : ℕ} {ι : Type u} {C : ι → Type v}
  [∀ i, Fintype (C i)] {W : Type w} [LinearOrder W]

theorem AllFaceDataCopy.exists_faceFamily_embedding
    (F : ∀ i, KGraph k (C i)) (H : KGraph k W) {ρ : Face (k-1) W → Option (Fin q)}
    {i : ι} (h : AllFaceDataCopy (F i) H ρ) :
    ∃ j : Palette.FaceFamily.Index F,
      ∃ g : Palette.Embedding (Palette.FaceFamily.palette F j) H.facePalette,
        ∀ s, ρ (g s) = none := by
  classical
  obtain ⟨f,hf⟩ := h
  let o : LinearOrder (C i) := LinearOrder.lift' f f.injective
  let : LinearOrder (C i) := o
  let e : C i ≃o Fin (Fintype.card (C i)) :=
    (Fintype.orderIsoFinOfCardEq (C i) rfl).symm
  let g := f.comp ((F i).relabelInverseEmbedding e.toEquiv)
  have hg : StrictMono g := fun _ _ hxy => e.symm.strictMono hxy
  let p := g.facePaletteHom hg
  let p' : Palette.Embedding (Palette.FaceFamily.palette F ⟨i,e.toEquiv⟩) H.facePalette :=
    ⟨p,(Face.map ⟨g,g.injective⟩).injective,p.map_tuple⟩
  refine ⟨⟨i,e.toEquiv⟩,p',?_⟩
  intro s
  have hh := hf (Face.map e.symm.toEmbedding s)
  have hcomp : e.symm.toEmbedding.trans ⟨f,f.injective⟩ =
      (⟨g,g.injective⟩ : Fin (Fintype.card (C i)) ↪ W) := by
    apply Function.Embedding.ext
    intro x
    rfl
  change ρ (Face.map ⟨g,g.injective⟩ s) = none
  simpa only [Face.map_comp,hcomp] using hh

theorem fullPairRootDichotomy.not_joinPartition
    (F : ∀ i, KGraph k (C i)) (H : KGraph k W)
    (h : fullPairRootDichotomy F H q) :
    ¬ Nonempty (Palette.JoinPartition (Palette.FaceFamily.palette F) H.facePalette (Fin q)) := by
  rintro ⟨P⟩
  rcases h P.color with ⟨e,he,r,hr⟩ | ⟨i,hi⟩
  · apply P.independent r (faceTuple e (H.uniform e he)) (faceTuple_mem_facePalette H e he)
    intro j
    exact hr _ (faceTuple_subset e (H.uniform e he) j)
  · obtain ⟨j,g,hg⟩ := hi.exists_faceFamily_embedding F H
    obtain ⟨s,hs⟩ := P.data_free j g
    exact hs (hg s)

end SingletonTransfer.KGraph
