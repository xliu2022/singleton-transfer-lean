module

public import SingletonTransfer.Reduced.Basic
public import SingletonTransfer.Palette.FaceFamily

/-!
# Palette colorings and reduced embeddings

An ordered face coloring extends to a consistent choice in every target face
class. Conversely, a reduced embedding into a constant palette pulls the index
order back to the original vertices and supplies a face coloring in that order.
Both constructions retain every vertex and every face of the source graph.
-/

@[expose] public section

namespace SingletonTransfer.ReducedGraph

universe u v w

variable {k s m : ℕ} {I : Type u} {V : Type v} [LinearOrder I]

/-- Extend the colors on embedded source faces to every target face class.
Only constituents on the embedded source indices need to be homogeneous. -/
noncomputable def embeddingOfHomogeneousColouring [LinearOrder V]
    {F : KGraph k V} {P : Palette k (Fin s)}
    (B : Face k I → Palette k (Fin s)) (hs : 0 < s)
    (χ : KGraph.FaceColouring F P) (f : V ↪o I)
    (hP : ∀ e, B (Face.map f.toEmbedding e) = P) :
    Embedding F (ofConstituents B hs) := by
  let χ' : Face (k - 1) I → Fin s :=
    Function.extend (Face.map f.toEmbedding) χ (fun _ => ⟨0, hs⟩)
  refine { vertexMap := f.toEmbedding, faceColours := χ', map_edge := ?_ }
  intro e he
  change (χ' ∘ KGraph.faceTuple (e.map f.toEmbedding) _) ∈
    (B (Face.map f.toEmbedding ⟨e, F.uniform e he⟩)).tuples
  rw [hP ⟨e, F.uniform e he⟩, ← KGraph.faceTuple_map e (F.uniform e he) f]
  have hχ : χ' ∘ (Face.map f.toEmbedding ∘ KGraph.faceTuple e (F.uniform e he)) =
      χ ∘ KGraph.faceTuple e (F.uniform e he) := by
    funext i
    exact (Face.map f.toEmbedding).injective.extend_apply χ
      (fun _ => ⟨0, hs⟩) (KGraph.faceTuple e (F.uniform e he) i)
  rw [hχ]
  exact χ.map_edge e he

/-- A face coloring embeds into the constant-palette reduced graph along
any increasing injection of the complete source vertex set. -/
noncomputable def embeddingOfFaceColouring [LinearOrder V]
    {F : KGraph k V} {P : Palette k (Fin s)} (hs : 0 < s)
    (χ : KGraph.FaceColouring F P) (f : V ↪o I) :
    Embedding F (ofPalette (I := I) P hs) :=
  embeddingOfHomogeneousColouring (fun _ => P) hs χ f (fun _ => rfl)

/-- A reduced embedding whose vertex map is increasing gives a coloring in
the specified source order. -/
def Embedding.faceColouring [LinearOrder V]
    {F : KGraph k V} {P : Palette k (Fin s)} {hs : 0 < s}
    (f : Embedding F (ofPalette (I := I) P hs))
    (hf : StrictMono f.vertexMap) : KGraph.FaceColouring F P := by
  apply KGraph.FaceColouring.ofEdgeMap
    (fun X => f.faceColours (Face.map f.vertexMap X))
  intro e he
  let g : V ↪o I := OrderEmbedding.ofStrictMono f.vertexMap hf
  have h := f.map_edge e he
  change (f.faceColours ∘ KGraph.faceTuple (e.map g.toEmbedding) _) ∈ P.tuples at h
  rw [← KGraph.faceTuple_map e (F.uniform e he) g] at h
  exact h

/-- Pulling back the index order accounts for every possible source order. -/
theorem Embedding.exists_colouring_order
    {F : KGraph k V} {P : Palette k (Fin s)} {hs : 0 < s}
    (f : Embedding F (ofPalette (I := I) P hs)) :
    ∃ o : LinearOrder V, letI : LinearOrder V := o
      Nonempty (KGraph.FaceColouring F P) := by
  let o : LinearOrder V := LinearOrder.lift' f.vertexMap f.vertexMap.injective
  let : LinearOrder V := o
  exact ⟨o, ⟨f.faceColouring (fun _ _ h => h)⟩⟩

/-- Once the index set accommodates every source vertex, reduced
embeddability is equivalent to colorability in some vertex order. -/
theorem embedding_ofPalette_iff [Fintype V]
    (F : KGraph k V) (P : Palette k (Fin s)) (hs : 0 < s)
    (hsize : Fintype.card V ≤ m) :
    Nonempty (Embedding F (ofPalette (I := Fin m) P hs)) ↔
      ∃ o : LinearOrder V, letI : LinearOrder V := o
        Nonempty (KGraph.FaceColouring F P) := by
  constructor
  · rintro ⟨f⟩
    exact f.exists_colouring_order
  · rintro ⟨o, hχ⟩
    let : LinearOrder V := o
    obtain ⟨χ⟩ := hχ
    let f : V ↪o Fin m :=
      (Fintype.orderIsoFinOfCardEq V rfl).symm.toOrderEmbedding.trans
        (Fin.castLEOrderEmb hsize)
    exact ⟨embeddingOfFaceColouring hs χ f⟩

variable {ι : Type w} {C : ι → Type v} [∀ i, Fintype (C i)]

/-- A palette deficient for all ordered forbidden face palettes gives a
reduced graph free of the original forbidden family. -/
theorem ofPalette_freeFamily_of_deficient (F : ∀ i, KGraph k (C i))
    {P : Palette k (Fin s)} (hs : 0 < s)
    (hP : Palette.Deficient (Palette.FaceFamily.palette F) P) :
    FreeFamily F (ofPalette (I := I) P hs) := by
  intro i hi
  obtain ⟨f⟩ := hi
  obtain ⟨o, hχ⟩ := f.exists_colouring_order
  exact (Palette.FaceFamily.deficient_iff_no_colouring_any_order F P).mp hP i o hχ

/-- The palette/reduced equivalence for a family with bounded vertex orders.
The bound counts isolated vertices as well. -/
theorem ofPalette_freeFamily_iff (F : ∀ i, KGraph k (C i))
    (P : Palette k (Fin s)) (hs : 0 < s)
    (hsize : ∀ i, Fintype.card (C i) ≤ m) :
    FreeFamily F (ofPalette (I := Fin m) P hs) ↔
      Palette.Deficient (Palette.FaceFamily.palette F) P := by
  constructor
  · intro h
    apply (Palette.FaceFamily.deficient_iff_no_colouring_any_order F P).mpr
    intro i o hχ
    exact h i ((embedding_ofPalette_iff (F i) P hs (hsize i)).mpr ⟨o, hχ⟩)
  · exact ofPalette_freeFamily_of_deficient F hs

end SingletonTransfer.ReducedGraph
