module

public import SingletonTransfer.Palette.FaceColouring

/-!
# Realizing prescribed face colours as actual graph embeddings

When the face colours along an increasing vertex injection agree with an
existing colouring, every source edge is an edge of the generated graph.
This includes every source vertex, whether or not it is incident to an edge.
-/

@[expose] public section

namespace SingletonTransfer.KGraph.FaceColouring

universe u v w
variable {k : ℕ} {V : Type u} {W : Type v} {C : Type w}
  [LinearOrder V] [Fintype W] [LinearOrder W] [DecidableEq C]
  {F : KGraph k V} {P : Palette k C}

/-- A prescribed copy of a face-coloured graph embeds in the generated graph. -/
def embedding_graphOfFaceColours (χ : FaceColouring F P)
    (ψ : Face (k - 1) W → C) (f : V ↪o W)
    (hψ : ∀ s, ψ (Face.map f.toEmbedding s) = χ s) :
    Embedding F (P.graphOfFaceColours ψ) where
  toFun := f
  injective := f.injective
  map_edge := by
    intro e he
    apply (Palette.mem_graphOfFaceColours P ψ (e.image f)
      (by rw [Finset.card_image_of_injective _ f.injective, F.uniform e he])).mpr
    rw [← faceTuple_image e (F.uniform e he) f]
    change (fun i => ψ (Face.map f.toEmbedding (faceTuple e (F.uniform e he) i))) ∈ P.tuples
    simp_rw [hψ]
    exact χ.map_edge e he

@[simp] theorem embedding_graphOfFaceColours_apply (χ : FaceColouring F P)
    (ψ : Face (k - 1) W → C) (f : V ↪o W)
    (hψ : ∀ s, ψ (Face.map f.toEmbedding s) = χ s) (v : V) :
    χ.embedding_graphOfFaceColours ψ f hψ v = f v := rfl

end SingletonTransfer.KGraph.FaceColouring

namespace SingletonTransfer.Palette

universe u v
variable {k : ℕ} {V : Type u} {C : Type v}
  [Fintype V] [LinearOrder V] [DecidableEq C]

/-- A single allowed tuple realized on the faces of a k-set makes that set an edge. -/
theorem generated_edge_of_tuple (P : Palette k C) (ψ : Face (k - 1) V → C)
    (f : Fin k ↪o V) (t : Fin k → C) (ht : t ∈ P.tuples)
    (hψ : ∀ i, ψ (Face.map f.toEmbedding
      (KGraph.faceTuple Finset.univ (by simp) i)) = t i) :
    Finset.univ.map f.toEmbedding ∈ (P.graphOfFaceColours ψ).edges := by
  apply (mem_graphOfFaceColours P ψ _ (by simp)).mpr
  rw [← KGraph.faceTuple_map Finset.univ (by simp) f]
  have heq : ψ ∘ (Face.map f.toEmbedding ∘
      KGraph.faceTuple Finset.univ (by simp)) = t := funext hψ
  exact heq.symm ▸ ht

end SingletonTransfer.Palette

