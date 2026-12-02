module

public import SingletonTransfer.Hypergraph.F32IndependentNeighborhoods
public import Mathlib.Data.Finset.Prod

/-! Actual single- and double-centre stars, with their injective witnesses. -/

@[expose] public section

namespace SingletonTransfer.F32

open ThreeGraph

def star (c k : ℕ) : ThreeGraph (Fin c ⊕ Fin k) where
  edges := Finset.univ.biUnion fun x : Fin c =>
    (Finset.univ : Finset (Fin k)).offDiag.image fun p =>
      {Sum.inl x, Sum.inr p.1, Sum.inr p.2}
  uniform := by
    intro e he
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    have hp' := Finset.mem_offDiag.mp hp
    exact Finset.card_triple_eq_three_iff.mpr
      ⟨Sum.inl_ne_inr, Sum.inl_ne_inr, fun h => hp'.2.2 (Sum.inr.inj h)⟩

theorem mem_star_edges {c k : ℕ} {e : Finset (Fin c ⊕ Fin k)} :
    e ∈ (star c k).edges ↔ ∃ x : Fin c, ∃ i j : Fin k,
      i ≠ j ∧ e = {Sum.inl x, Sum.inr i, Sum.inr j} := by
  simp only [star, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_offDiag, true_and]
  constructor
  · rintro ⟨x,p,hp,he⟩
    exact ⟨x,p.1,p.2,hp,he.symm⟩
  · rintro ⟨x,i,j,hij,rfl⟩
    exact ⟨x,(i,j),hij,rfl⟩

theorem star_edge {c k : ℕ} (x : Fin c) {i j : Fin k} (hij : i ≠ j) :
    (star c k).Edge (Sum.inl x) (Sum.inr i) (Sum.inr j) :=
  mem_star_edges.mpr ⟨x,i,j,hij,rfl⟩

theorem star_has_edge {c k : ℕ} (hc : 0 < c) (hk : 2 ≤ k) :
    (star c k).edges.Nonempty := by
  let x : Fin c := ⟨0,hc⟩
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  exact ⟨_, star_edge x (show i ≠ j by simp [i,j])⟩

universe u
variable {V : Type u} [DecidableEq V]

structure StarWitness (G : ThreeGraph V) (c k : ℕ) where
  vertex : (Fin c ⊕ Fin k) ↪ V
  edge : ∀ x i j, i ≠ j → G.Edge (vertex (Sum.inl x))
    (vertex (Sum.inr i)) (vertex (Sum.inr j))

namespace StarWitness

variable {G : ThreeGraph V} {c k : ℕ}

def center (S : StarWitness G c k) (x : Fin c) : V := S.vertex (Sum.inl x)
def leaf (S : StarWitness G c k) (i : Fin k) : V := S.vertex (Sum.inr i)

theorem center_injective (S : StarWitness G c k) : Function.Injective S.center :=
  S.vertex.injective.comp Sum.inl_injective

theorem leaf_injective (S : StarWitness G c k) : Function.Injective S.leaf :=
  S.vertex.injective.comp Sum.inr_injective

theorem center_ne_leaf (S : StarWitness G c k) (x : Fin c) (i : Fin k) :
    S.center x ≠ S.leaf i := fun h => Sum.inl_ne_inr (S.vertex.injective h)

def embedding (S : StarWitness G c k) : ThreeGraph.Embedding (star c k) G := by
  let f : KGraph.Embedding (star c k).toKGraph G.toKGraph := {
    toFun := S.vertex
    injective := S.vertex.injective
    map_edge := by
      intro e he
      obtain ⟨x,i,j,hij,rfl⟩ := mem_star_edges.mp he
      simpa only [Finset.image_insert, Finset.image_singleton, ThreeGraph.toKGraph,
        ThreeGraph.Edge] using S.edge x i j hij }
  exact f.toThreeGraph

end StarWitness

def starWitnessOfEmbedding {G : ThreeGraph V} {c k : ℕ}
    (f : ThreeGraph.Embedding (star c k) G) : StarWitness G c k where
  vertex := ⟨f,f.injective⟩
  edge := fun x _ _ hij => f.map_edge (star_edge x hij)

theorem star_embedding_iff {G : ThreeGraph V} {c k : ℕ} :
    Nonempty (ThreeGraph.Embedding (star c k) G) ↔ Nonempty (StarWitness G c k) :=
  ⟨fun ⟨f⟩ => ⟨starWitnessOfEmbedding f⟩, fun ⟨S⟩ => ⟨S.embedding⟩⟩

def collapseCenters (c k : ℕ) : KGraph.Hom (star c k).toKGraph (star 1 k).toKGraph where
  toFun := Sum.map (fun _ => 0) id
  map_edge := by
    intro e he
    obtain ⟨x,i,j,hij,rfl⟩ := mem_star_edges.mp he
    simpa only [Finset.image_insert, Finset.image_singleton, Sum.map_inl, Sum.map_inr,
      id_eq, ThreeGraph.toKGraph, ThreeGraph.Edge] using star_edge (0 : Fin 1) hij

end SingletonTransfer.F32
