module

public import SingletonTransfer.Reduced.Basic
public import SingletonTransfer.Hypergraph.Relabel

/-! Actual reduced embeddings compose with arbitrary source graph embeddings. -/

@[expose] public section

namespace SingletonTransfer.ReducedGraph

universe u v w
variable {k : ℕ} {I : Type u} {V : Type v} {W : Type w} [LinearOrder I] [DecidableEq W]

def Embedding.precomp {F : KGraph k V} {G : KGraph k W} {R : ReducedGraph k I}
    (g : Embedding G R) (f : KGraph.Embedding F G) : Embedding F R where
  vertexMap := (⟨f,f.injective⟩ : V ↪ W).trans g.vertexMap
  faceColours := g.faceColours
  map_edge s hs := by
    have h := g.map_edge (s.image f) (f.map_edge s hs)
    have he : Face.map g.vertexMap ⟨s.image f,G.uniform _ (f.map_edge s hs)⟩ =
        Face.map ((⟨f,f.injective⟩ : V ↪ W).trans g.vertexMap) ⟨s,F.uniform s hs⟩ := by
      apply Subtype.ext
      change (s.image f).map g.vertexMap = s.map ((⟨f,f.injective⟩ : V ↪ W).trans g.vertexMap)
      rw [Finset.map_eq_image,Finset.map_eq_image,Finset.image_image]
      rfl
    exact Eq.mp (congrArg (fun E => R.sectionTuple g.faceColours E ∈ R.tuples E) he) h

end SingletonTransfer.ReducedGraph
