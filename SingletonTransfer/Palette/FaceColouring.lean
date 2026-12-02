module

public import SingletonTransfer.Hypergraph.Faces
public import SingletonTransfer.Hypergraph.Relabel

/-!
# Ordered face colourings and their generated hypergraphs

Every `(k-1)`-face of the ambient vertex type receives a colour. The palette
of an ordered graph records the vertex-deletion tuple of each edge. A face
colouring is exactly a homomorphism from that palette.
-/

@[expose] public section

namespace SingletonTransfer

universe u v w z

namespace KGraph

variable {k : ℕ} {V : Type u} {W : Type v} {C : Type w} {D : Type z}
  [LinearOrder V] [LinearOrder W]

/-- The palette of all ordered edge-face tuples, on the full face type. -/
def facePalette (G : KGraph k V) : Palette k (Face (k - 1) V) where
  tuples := Finset.univ.image fun e : G.edges => faceTuple e.val (G.uniform _ e.property)

@[simp] theorem mem_facePalette {G : KGraph k V} {t : Fin k → Face (k - 1) V} :
    t ∈ G.facePalette.tuples ↔
      ∃ e : G.edges, faceTuple e.val (G.uniform _ e.property) = t := by
  simp [facePalette]

theorem faceTuple_mem_facePalette (G : KGraph k V) (e : Finset V) (he : e ∈ G.edges) :
    faceTuple e (G.uniform e he) ∈ G.facePalette.tuples :=
  mem_facePalette.mpr ⟨⟨e, he⟩, rfl⟩

theorem facePalette_rainbow (G : KGraph k V) : G.facePalette.Rainbow := by
  intro t ht
  obtain ⟨e, rfl⟩ := mem_facePalette.mp ht
  exact faceTuple_injective e.val (G.uniform _ e.property)

@[simp] theorem facePalette_tuples_nonempty_iff (G : KGraph k V) :
    G.facePalette.tuples.Nonempty ↔ G.edges.Nonempty := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨e, _⟩ := mem_facePalette.mp ht
    exact ⟨e.val, e.property⟩
  · rintro ⟨e, he⟩
    exact ⟨_, faceTuple_mem_facePalette G e he⟩

theorem facePalette_tuples_nonempty {G : KGraph k V} (hG : G.edges.Nonempty) :
    G.facePalette.tuples.Nonempty := (facePalette_tuples_nonempty_iff G).mpr hG

/-- A total face colouring is precisely a palette homomorphism. -/
abbrev FaceColouring (G : KGraph k V) (P : Palette k C) := Palette.Hom G.facePalette P

theorem faceColouring_iff_hom (G : KGraph k V) (P : Palette k C) :
    Nonempty (FaceColouring G P) ↔ Nonempty (Palette.Hom G.facePalette P) := Iff.rfl

/-- An ordered edge-preserving injection induces the map of face palettes. -/
def facePaletteHomOfOrderEmbedding (F : KGraph k V) (G : KGraph k W)
    (f : V ↪o W) (hmap : ∀ e ∈ F.edges, e.image f ∈ G.edges) :
    Palette.Hom F.facePalette G.facePalette where
  toFun := Face.map f.toEmbedding
  map_tuple := by
    intro t ht
    obtain ⟨e, rfl⟩ := mem_facePalette.mp ht
    apply mem_facePalette.mpr
    refine ⟨⟨e.val.image f, hmap e.val e.property⟩, ?_⟩
    exact (faceTuple_image e.val (F.uniform _ e.property) f).symm

/-- The same construction for an actual graph embedding with a monotonicity
proof in the specified vertex orders. -/
def Embedding.facePaletteHom {F : KGraph k V} {G : KGraph k W}
    (f : Embedding F G) (hf : StrictMono f) : Palette.Hom F.facePalette G.facePalette :=
  facePaletteHomOfOrderEmbedding F G (OrderEmbedding.ofStrictMono f hf) f.map_edge

namespace FaceColouring

variable {G : KGraph k V} {P : Palette k C} {Q : Palette k D}

/-- Build the colouring from its total face function and edge conditions. -/
def ofEdgeMap (χ : Face (k - 1) V → C)
    (hχ : ∀ e (he : e ∈ G.edges), (χ ∘ faceTuple e (G.uniform e he)) ∈ P.tuples) :
    FaceColouring G P where
  toFun := χ
  map_tuple := by
    intro t ht
    obtain ⟨e, rfl⟩ := mem_facePalette.mp ht
    exact hχ e.val e.property

@[simp] theorem ofEdgeMap_apply (χ : Face (k - 1) V → C)
    (hχ : ∀ e (he : e ∈ G.edges), (χ ∘ faceTuple e (G.uniform e he)) ∈ P.tuples)
    (s : Face (k - 1) V) : ofEdgeMap χ hχ s = χ s := rfl

theorem map_edge (χ : FaceColouring G P) (e : Finset V) (he : e ∈ G.edges) :
    (χ ∘ faceTuple e (G.uniform e he)) ∈ P.tuples :=
  χ.map_tuple _ (faceTuple_mem_facePalette G e he)

/-- Palette homomorphisms may be postcomposed with the colouring. -/
def postcomp (χ : FaceColouring G P) (f : Palette.Hom P Q) : FaceColouring G Q := f.comp χ

@[simp] theorem postcomp_apply (χ : FaceColouring G P) (f : Palette.Hom P Q)
    (s : Face (k - 1) V) : χ.postcomp f s = f (χ s) := rfl

/-- Restrict along any actual graph embedding preserving the two orders. -/
def pullback {F : KGraph k W} (χ : FaceColouring G P) (f : Embedding F G)
    (hf : StrictMono f) : FaceColouring F P := χ.comp (f.facePaletteHom hf)

/-- The order-embedding form is convenient for finite coloured structures. -/
def pullbackOrderEmbedding {F : KGraph k W} (χ : FaceColouring G P) (f : W ↪o V)
    (hmap : ∀ e ∈ F.edges, e.image f ∈ G.edges) : FaceColouring F P :=
  χ.comp (facePaletteHomOfOrderEmbedding F G f hmap)

/-- Restriction retains all faces of the induced vertex set. -/
def induce (χ : FaceColouring G P) (S : Finset V) : FaceColouring (G.induce S) P :=
  χ.pullback (G.induceEmbedding S) (fun _ _ h => h)

/-- Transport the vertex order and the colouring together. -/
def relabel (χ : FaceColouring G P) (e : V ≃o W) :
    FaceColouring (G.relabel e.toEquiv) P :=
  χ.pullback (G.relabelInverseEmbedding e.toEquiv) e.symm.strictMono

end FaceColouring

theorem faceColouring_relabel_iff (G : KGraph k V) (P : Palette k C) (e : V ≃o W) :
    Nonempty (FaceColouring (G.relabel e.toEquiv) P) ↔ Nonempty (FaceColouring G P) := by
  constructor
  · rintro ⟨χ⟩
    exact ⟨χ.pullback (G.relabelEmbedding e.toEquiv) e.strictMono⟩
  · rintro ⟨χ⟩
    exact ⟨χ.relabel e⟩

end KGraph

namespace Palette

variable {k : ℕ} {V : Type u} {C : Type v}
  [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Retain exactly the `k`-sets whose ordered face colours form an allowed
tuple. All vertices and all face colours remain explicit. -/
def graphOfFaceColours (P : Palette k C) (χ : Face (k - 1) V → C) : KGraph k V where
  edges := (Finset.univ.filter fun e : Face k V =>
    (χ ∘ KGraph.faceTuple e.val e.property) ∈ P.tuples).image Subtype.val
  uniform := by
    intro e he
    obtain ⟨s, _hs, rfl⟩ := Finset.mem_image.mp he
    exact s.property

theorem mem_graphOfFaceColours (P : Palette k C) (χ : Face (k - 1) V → C)
    (e : Finset V) (he : e.card = k) :
    e ∈ (P.graphOfFaceColours χ).edges ↔ (χ ∘ KGraph.faceTuple e he) ∈ P.tuples := by
  constructor
  · intro h
    obtain ⟨s, hs, hse⟩ := Finset.mem_image.mp h
    have htuple := (Finset.mem_filter.mp hs).2
    have heq := KGraph.faceTuple_congr hse s.property he
    simpa only [heq] using htuple
  · intro h
    exact Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- The generating assignment is an actual colouring of the generated graph. -/
def graphOfFaceColours_colouring (P : Palette k C) (χ : Face (k - 1) V → C) :
    KGraph.FaceColouring (P.graphOfFaceColours χ) P :=
  KGraph.FaceColouring.ofEdgeMap χ (fun e he =>
    (mem_graphOfFaceColours P χ e ((P.graphOfFaceColours χ).uniform e he)).mp he)

@[simp] theorem graphOfFaceColours_colouring_apply
    (P : Palette k C) (χ : Face (k - 1) V → C) (s : Face (k - 1) V) :
    P.graphOfFaceColours_colouring χ s = χ s := rfl

end Palette

end SingletonTransfer
