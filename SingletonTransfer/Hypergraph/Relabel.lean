module

public import SingletonTransfer.Hypergraph.Blowup

/-!
# Relabelling and induced uniform hypergraphs

These operations retain the complete vertex type, including isolated vertices.
Relabelling preserves the number of edges. Inducing on a finite vertex set
counts exactly those old edges contained in that set.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w

variable {k : ℕ} {V : Type u} {W : Type v} {U : Type w}
  [DecidableEq V] [DecidableEq W] [DecidableEq U]

/-- Transport every edge along a vertex equivalence. -/
def relabel (G : KGraph k V) (e : V ≃ W) : KGraph k W where
  edges := G.edges.image (fun s => s.image e)
  uniform := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.card_image_of_injective s e.injective]
    exact G.uniform s hs

omit [DecidableEq V] in
@[simp] theorem mem_edges_relabel (G : KGraph k V) (e : V ≃ W) (s : Finset V) :
    s.image e ∈ (G.relabel e).edges ↔ s ∈ G.edges := by
  constructor
  · intro hs
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hs
    exact (Finset.image_injective e.injective heq) ▸ ht
  · exact fun hs => Finset.mem_image.mpr ⟨s, hs, rfl⟩

/-- The forward equivalence is an embedding. -/
def relabelEmbedding (G : KGraph k V) (e : V ≃ W) : Embedding G (G.relabel e) where
  toFun := e
  injective := e.injective
  map_edge := fun s hs => (mem_edges_relabel G e s).mpr hs

/-- The inverse equivalence is an embedding as well. -/
def relabelInverseEmbedding (G : KGraph k V) (e : V ≃ W) :
    Embedding (G.relabel e) G where
  toFun := e.symm
  injective := e.symm.injective
  map_edge := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    simpa only [Finset.image_image, Equiv.symm_comp_self, Finset.image_id] using ht

omit [DecidableEq V] in
@[simp] theorem card_edges_relabel (G : KGraph k V) (e : V ≃ W) :
    (G.relabel e).edges.card = G.edges.card :=
  Finset.card_image_of_injective _ (Finset.image_injective e.injective)

/-- The induced graph on `S` has precisely the old edges contained in `S`. -/
def induce (G : KGraph k V) (S : Finset V) : KGraph k S :=
  G.clone Subtype.val

@[simp] theorem mem_edges_induce (G : KGraph k V) (S : Finset V) (e : Finset S) :
    e ∈ (G.induce S).edges ↔ e.image Subtype.val ∈ G.edges := by
  rw [induce, mem_clone]
  constructor
  · exact And.right
  · intro he
    refine ⟨?_, he⟩
    simpa only [Finset.card_image_of_injective e Subtype.val_injective] using G.uniform _ he

/-- The original vertex of an induced vertex gives an embedding. -/
def induceEmbedding (G : KGraph k V) (S : Finset V) : Embedding (G.induce S) G :=
  G.cloneEmbedding Subtype.val Subtype.val_injective

/-- Induction retains exactly the edges whose vertices all lie in the chosen set. -/
theorem card_edges_induce (G : KGraph k V) (S : Finset V) :
    (G.induce S).edges.card = (G.edges.filter (· ⊆ S)).card := by
  apply Finset.card_bij (fun e _ => e.image Subtype.val)
  · intro e he
    refine Finset.mem_filter.mpr ⟨(mem_edges_induce G S e).mp he, ?_⟩
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact v.property
  · intro e _ f _ hef
    exact Finset.image_injective Subtype.val_injective hef
  · intro e he
    obtain ⟨heG, heS⟩ := Finset.mem_filter.mp he
    let t : Finset S := e.subtype (· ∈ S)
    have himage : t.image Subtype.val = e := by
      ext x
      constructor
      · intro hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_subtype.mp hv
      · intro hx
        exact Finset.mem_image.mpr ⟨⟨x, heS hx⟩, Finset.mem_subtype.mpr hx, rfl⟩
    refine ⟨t, ?_, himage⟩
    rw [mem_edges_induce, himage]
    exact heG

end SingletonTransfer.KGraph
