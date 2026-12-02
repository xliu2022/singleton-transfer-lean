module

public import SingletonTransfer.Hypergraph.Codegree
public import SingletonTransfer.Hypergraph.Relation

/-!
# An induced hypergraph on an injectively sampled vertex set

The vertex labels of the sample are retained, while the edge relation is
exactly the pullback of the host relation. This makes the counting statements
used in probabilistic sampling agree with the combinatorial codegrees.
-/

@[expose] public section

namespace SingletonTransfer.ThreeGraph

universe u v w
variable {V : Type u} {W : Type v} {U : Type w}
  [DecidableEq V] [DecidableEq W] [DecidableEq U] [Fintype W]

/-- Restrict the host to an injective sample, retaining the sample labels. -/
def pullback (G : ThreeGraph V) (f : W ↪ V) : ThreeGraph W :=
  ofRelation (fun x y z => G.Edge (f x) (f y) (f z)) (by
    intro x y z h
    obtain ⟨hxy,hxz,hyz⟩ := G.edge_distinct h
    exact ⟨fun h => hxy (congrArg f h), fun h => hxz (congrArg f h),
      fun h => hyz (congrArg f h)⟩)

@[simp] theorem edge_pullback (G : ThreeGraph V) (f : W ↪ V) (x y z : W) :
    (G.pullback f).Edge x y z ↔ G.Edge (f x) (f y) (f z) := by
  apply edge_ofRelation_iff
  · intro x y z h
    obtain ⟨hxy,hxz,hyz⟩ := G.edge_distinct h
    exact ⟨fun h => hxy (congrArg f h), fun h => hxz (congrArg f h),
      fun h => hyz (congrArg f h)⟩
  · intro x y z
    exact G.edge_swap_left _ _ _
  · intro x y z
    exact G.edge_rotate _ _ _

def pullbackEmbedding (G : ThreeGraph V) (f : W ↪ V) : Embedding (G.pullback f) G where
  toFun := f
  injective := f.injective
  map_edge := (edge_pullback G f _ _ _).mp

theorem Free.pullback {G : ThreeGraph V} {F : ThreeGraph U}
    (h : G.Free F) (f : W ↪ V) : (G.pullback f).Free F := by
  rintro ⟨g⟩
  exact h ⟨(G.pullbackEmbedding f).comp g⟩

variable [Fintype V]

theorem neighbors_pullback (G : ThreeGraph V) (f : W ↪ V) (x y : W) :
    (G.pullback f).neighbors x y =
      Finset.univ.filter (fun z => f z ∈ G.neighbors (f x) (f y)) := by
  ext z
  simp only [mem_neighbors, edge_pullback, Finset.mem_filter, Finset.mem_univ, true_and]

theorem codegree_pullback (G : ThreeGraph V) (f : W ↪ V) (x y : W) :
    (G.pullback f).codegree x y =
      (Finset.univ.filter (fun z => f z ∈ G.neighbors (f x) (f y))).card := by
  rw [codegree, neighbors_pullback]

end SingletonTransfer.ThreeGraph
