module

public import SingletonTransfer.Density.Codegree
public import SingletonTransfer.Density.GeneralCodegree

/-! The two finite three-graph representations have identical embeddings,
neighbourhoods, and asymptotic minimum-codegree densities. -/

@[expose] public section

namespace SingletonTransfer

universe u v

namespace KGraph

variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]

def toThreeGraph (G : KGraph 3 V) : ThreeGraph V := ⟨G.edges, G.uniform⟩

@[simp] theorem toThreeGraph_toKGraph (G : KGraph 3 V) :
    G.toThreeGraph.toKGraph = G := by cases G; rfl

def Embedding.toThreeGraph {F : KGraph 3 V} {G : KGraph 3 W}
    (f : Embedding F G) : ThreeGraph.Embedding F.toThreeGraph G.toThreeGraph where
  toFun := f
  injective := f.injective
  map_edge := by
    intro x y z h
    simpa only [ThreeGraph.Edge, KGraph.toThreeGraph, Finset.image_insert, Finset.image_singleton] using
      f.map_edge {x,y,z} h

end KGraph

namespace ThreeGraph

variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]

@[simp] theorem toKGraph_toThreeGraph (G : ThreeGraph V) :
    G.toKGraph.toThreeGraph = G := by cases G; rfl

def Embedding.toKGraph {F : ThreeGraph V} {G : ThreeGraph W}
    (f : Embedding F G) : KGraph.Embedding F.toKGraph G.toKGraph where
  toFun := f
  injective := f.injective
  map_edge := fun _ h => f.map_mem_edges h

theorem embedding_toKGraph_iff (F : ThreeGraph V) (G : ThreeGraph W) :
    Nonempty (KGraph.Embedding F.toKGraph G.toKGraph) ↔ Nonempty (Embedding F G) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.toThreeGraph⟩
  · rintro ⟨f⟩
    exact ⟨f.toKGraph⟩

variable [Fintype V]

theorem neighbors_toKGraph (G : ThreeGraph V) (x y : V) :
    G.toKGraph.neighbors {x,y} = G.neighbors x y := by
  ext z
  rw [KGraph.mem_neighbors, mem_neighbors]
  change {z,x,y} ∈ G.edges ↔ {x,y,z} ∈ G.edges
  have heq : ({z,x,y} : Finset V) = {x,y,z} := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [heq]

theorem codegree_toKGraph (G : ThreeGraph V) (x y : V) :
    G.toKGraph.codegree {x,y} = G.codegree x y := by
  simp only [KGraph.codegree, codegree, neighbors_toKGraph]

theorem hasMinCodegree_toKGraph (G : ThreeGraph V) (d : ℝ) :
    G.toKGraph.HasMinCodegree d ↔ G.HasMinCodegree d := by
  constructor
  · intro h x y hxy
    simpa only [codegree_toKGraph] using h {x,y} (by simp [hxy])
  · intro h e he
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp (show e.card = 2 by omega)
    simpa only [codegree_toKGraph] using h x y hxy

end ThreeGraph

namespace CodegreeDensity

variable {V : Type u} [DecidableEq V]

theorem realizable_toKGraph_iff (F : ThreeGraph V) (d : ℝ) :
    GeneralCodegreeDensity.realizable (fun _ : Unit => F.toKGraph) d ↔ realizable F d := by
  constructor
  · intro h N
    obtain ⟨n,hn,G,hfree,hdegree⟩ := h N
    refine ⟨n,hn,G.toThreeGraph,?_,?_⟩
    · rintro ⟨f⟩
      exact hfree () ⟨f.toKGraph⟩
    · exact (ThreeGraph.hasMinCodegree_toKGraph G.toThreeGraph _).mp hdegree
  · intro h N
    obtain ⟨n,hn,G,hfree,hdegree⟩ := h N
    refine ⟨n,hn,G.toKGraph,?_,(ThreeGraph.hasMinCodegree_toKGraph G _).mpr hdegree⟩
    intro _ hemb
    exact hfree ((ThreeGraph.embedding_toKGraph_iff F G).mp hemb)

theorem density_toKGraph (F : ThreeGraph V) :
    GeneralCodegreeDensity.density (fun _ : Unit => F.toKGraph) = density F := by
  unfold GeneralCodegreeDensity.density density
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, GeneralCodegreeDensity.admissible, admissible,
    realizable_toKGraph_iff]

end CodegreeDensity
end SingletonTransfer
