module

public import SingletonTransfer.Palette.FaceFamily
public import SingletonTransfer.Palette.Embeddings

/-! Order-preserving graph embeddings retain injectivity on the full face type. -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v
variable {k : ℕ} {V : Type u} {W : Type v} [LinearOrder V] [LinearOrder W]

def Embedding.facePaletteEmbedding {F : KGraph k V} {H : KGraph k W}
    (f : Embedding F H) (hf : StrictMono f) : Palette.Embedding F.facePalette H.facePalette :=
  ⟨Face.map ⟨f,f.injective⟩,(Face.map ⟨f,f.injective⟩).injective,
    (f.facePaletteHom hf).map_tuple⟩

end SingletonTransfer.KGraph

namespace SingletonTransfer.Palette.FaceFamily

universe u v w
variable {k : ℕ} {ι : Type u} {C : ι → Type v} [∀ i, Fintype (C i)]

theorem exists_index_of_embedding (F : ∀ i, KGraph k (C i)) (i : ι)
    [LinearOrder (C i)] {D : Type w} {P : Palette k D}
    (f : Embedding (F i).facePalette P) :
    ∃ j : Index F, Nonempty (Embedding (palette F j) P) := by
  let e : C i ≃o Fin (Fintype.card (C i)) :=
    (Fintype.orderIsoFinOfCardEq (C i) rfl).symm
  let g := ((F i).relabelInverseEmbedding e.toEquiv).facePaletteEmbedding e.symm.strictMono
  exact ⟨⟨i,e.toEquiv⟩,⟨f.comp g⟩⟩

end SingletonTransfer.Palette.FaceFamily
