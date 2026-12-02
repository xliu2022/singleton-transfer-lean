module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset

/-!
# Finite three-uniform hypergraphs

The ambient vertex type is part of the graph, so isolated vertices are retained.
Edges are unordered three-element finite sets. An embedding is injective and
edge-preserving; it is not required to preserve nonedges.
-/

@[expose] public section

namespace SingletonTransfer

universe u v w

structure ThreeGraph (V : Type u) [DecidableEq V] where
  edges : Finset (Finset V)
  uniform : ∀ e ∈ edges, e.card = 3

namespace ThreeGraph

variable {V : Type u} {W : Type v} {U : Type w}
  [DecidableEq V] [DecidableEq W] [DecidableEq U]

def Edge (G : ThreeGraph V) (x y z : V) : Prop := {x, y, z} ∈ G.edges

instance (G : ThreeGraph V) (x y z : V) : Decidable (G.Edge x y z) :=
  inferInstanceAs (Decidable ({x, y, z} ∈ G.edges))

theorem edge_distinct {G : ThreeGraph V} {x y z : V} (h : G.Edge x y z) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z :=
  Finset.card_triple_eq_three_iff.mp (G.uniform _ h)

@[simp] theorem edge_swap_left (G : ThreeGraph V) (x y z : V) :
    G.Edge x y z ↔ G.Edge y x z := by
  simp only [Edge, Finset.insert_comm]

@[simp] theorem edge_swap_right (G : ThreeGraph V) (x y z : V) :
    G.Edge x y z ↔ G.Edge x z y := by
  simp only [Edge, Finset.pair_comm]

theorem edge_rotate (G : ThreeGraph V) (x y z : V) :
    G.Edge x y z ↔ G.Edge y z x := by
  rw [edge_swap_left, edge_swap_right]

@[simp] theorem not_edge_repeat_left (G : ThreeGraph V) (x z : V) :
    ¬ G.Edge x x z := fun h => (edge_distinct h).1 rfl

@[simp] theorem not_edge_repeat_right (G : ThreeGraph V) (x y : V) :
    ¬ G.Edge x y y := fun h => (edge_distinct h).2.2 rfl

@[simp] theorem not_edge_repeat_outer (G : ThreeGraph V) (x y : V) :
    ¬ G.Edge x y x := fun h => (edge_distinct h).2.1 rfl

theorem mem_edges_iff {G : ThreeGraph V} {e : Finset V} :
    e ∈ G.edges ↔ ∃ x y z, e = {x, y, z} ∧ G.Edge x y z := by
  constructor
  · intro he
    obtain ⟨x, y, z, _, _, _, hxyz⟩ := Finset.card_eq_three.mp (G.uniform e he)
    exact ⟨x, y, z, hxyz, by simpa [Edge, ← hxyz] using he⟩
  · rintro ⟨x, y, z, rfl, he⟩
    exact he

structure Embedding (G : ThreeGraph V) (H : ThreeGraph W) where
  toFun : V → W
  injective : Function.Injective toFun
  map_edge : ∀ {x y z}, G.Edge x y z → H.Edge (toFun x) (toFun y) (toFun z)

instance {G : ThreeGraph V} {H : ThreeGraph W} :
    CoeFun (Embedding G H) (fun _ => V → W) := ⟨Embedding.toFun⟩

namespace Embedding

def refl (G : ThreeGraph V) : Embedding G G where
  toFun := id
  injective := Function.injective_id
  map_edge := id

def comp {G : ThreeGraph V} {H : ThreeGraph W} {K : ThreeGraph U}
    (g : Embedding H K) (f : Embedding G H) : Embedding G K where
  toFun := g ∘ f
  injective := g.injective.comp f.injective
  map_edge := fun h => g.map_edge (f.map_edge h)

@[simp] theorem refl_apply (G : ThreeGraph V) (x : V) : refl G x = x := rfl

@[simp] theorem comp_apply {G : ThreeGraph V} {H : ThreeGraph W} {K : ThreeGraph U}
    (g : Embedding H K) (f : Embedding G H) (x : V) : g.comp f x = g (f x) := rfl

theorem map_mem_edges {G : ThreeGraph V} {H : ThreeGraph W}
    (f : Embedding G H) {e : Finset V} (he : e ∈ G.edges) :
    e.image f ∈ H.edges := by
  obtain ⟨x, y, z, rfl, h⟩ := mem_edges_iff.mp he
  simpa only [Edge, Finset.image_insert, Finset.image_singleton] using f.map_edge h

end Embedding

def IsFree (F : ThreeGraph V) (G : ThreeGraph W) : Prop :=
  IsEmpty (Embedding F G)

theorem isFree_iff {F : ThreeGraph V} {G : ThreeGraph W} :
    F.IsFree G ↔ ¬ Nonempty (Embedding F G) := by
  constructor
  · rintro h ⟨f⟩
    exact h.false f
  · intro h
    exact ⟨fun f => h ⟨f⟩⟩

/-- Host-first notation for forbidding an injective, noninduced copy. -/
def Free (G : ThreeGraph V) (F : ThreeGraph W) : Prop :=
  ¬ Nonempty (Embedding F G)

theorem free_iff_isFree {G : ThreeGraph V} {F : ThreeGraph W} :
    G.Free F ↔ F.IsFree G := isFree_iff.symm

theorem not_isFree_self (F : ThreeGraph V) : ¬ F.IsFree F := by
  intro h
  exact h.false (Embedding.refl F)

def empty (V : Type u) [DecidableEq V] : ThreeGraph V where
  edges := ∅
  uniform := by simp

@[simp] theorem not_edge_empty (x y z : V) : ¬ (empty V).Edge x y z := by
  simp [Edge, empty]

/-- The induced hypergraph on `S`, retaining every vertex of `S`. -/
def induce (G : ThreeGraph V) (S : Finset V) : ThreeGraph ↥S where
  edges := Finset.univ.filter (fun e : Finset ↥S => e.image Subtype.val ∈ G.edges)
  uniform := by
    intro e he
    have he' := (Finset.mem_filter.mp he).2
    simpa only [Finset.card_image_of_injective e Subtype.val_injective] using G.uniform _ he'

@[simp] theorem edge_induce (G : ThreeGraph V) (S : Finset V) (x y z : ↥S) :
    (G.induce S).Edge x y z ↔ G.Edge x.val y.val z.val := by
  simp [Edge, induce]

def induceEmbedding (G : ThreeGraph V) (S : Finset V) : Embedding (G.induce S) G where
  toFun := Subtype.val
  injective := Subtype.val_injective
  map_edge := (edge_induce G S _ _ _).mp

theorem IsFree.induce {F : ThreeGraph W} {G : ThreeGraph V}
    (h : F.IsFree G) (S : Finset V) : F.IsFree (G.induce S) := by
  constructor
  intro f
  exact h.false ((G.induceEmbedding S).comp f)

theorem Free.induce {F : ThreeGraph W} {G : ThreeGraph V}
    (h : G.Free F) (S : Finset V) : (G.induce S).Free F := by
  rintro ⟨f⟩
  exact h ⟨(G.induceEmbedding S).comp f⟩

/-- Transport along a vertex equivalence, preserving all isolated vertices. -/
def relabel (G : ThreeGraph V) (e : V ≃ W) : ThreeGraph W where
  edges := G.edges.image (fun t => t.image e)
  uniform := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.card_image_of_injective s e.injective]
    exact G.uniform s hs

@[simp] theorem edge_relabel (G : ThreeGraph V) (e : V ≃ W) (x y z : V) :
    (G.relabel e).Edge (e x) (e y) (e z) ↔ G.Edge x y z := by
  change {e x, e y, e z} ∈ G.edges.image (fun t => t.image e) ↔ _
  have htriple : ({x,y,z} : Finset V).image e = {e x, e y, e z} := by simp
  rw [← htriple, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, h⟩
    have heq : s = {x,y,z} := (Finset.image_injective e.injective) h
    simpa only [← heq, Edge] using hs
  · intro h
    exact ⟨{x,y,z}, h, rfl⟩

def relabelEmbedding (G : ThreeGraph V) (e : V ≃ W) : Embedding G (G.relabel e) where
  toFun := e
  injective := e.injective
  map_edge := (edge_relabel G e _ _ _).mpr

def relabelInverseEmbedding (G : ThreeGraph V) (e : V ≃ W) :
    Embedding (G.relabel e) G where
  toFun := e.symm
  injective := e.symm.injective
  map_edge := by
    intro x y z h
    apply (edge_relabel G e (e.symm x) (e.symm y) (e.symm z)).mp
    simpa using h

@[simp] theorem free_relabel {G : ThreeGraph V} {F : ThreeGraph U} (e : V ≃ W) :
    (G.relabel e).Free F ↔ G.Free F := by
  constructor
  · rintro h ⟨f⟩
    exact h ⟨(G.relabelEmbedding e).comp f⟩
  · rintro h ⟨f⟩
    exact h ⟨(G.relabelInverseEmbedding e).comp f⟩

end ThreeGraph
end SingletonTransfer
