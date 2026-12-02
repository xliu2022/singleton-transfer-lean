module

public import SingletonTransfer.Constructions.TypedPatternLinearity
public import SingletonTransfer.Constructions.TypedPatternColorForcing
public import SingletonTransfer.Hypergraph.Uniform

/-!
# A finite graph simultaneously realizing all typed pattern colors

The graph is the literal union of the tagged linear pattern copies. Every
vertex coloring induces a type coloring for which every prescribed graph
has an actual injective embedding with exactly the induced colors.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TypedPattern

open Finset FiniteCSP

universe u v

variable {Q : Type u} {P : Type v} [Fintype Q] [DecidableEq Q]
  [Fintype P] {H q k : ℕ}

def graph (hq : 0 < q) (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (G : ∀ p, KGraph k (Fin (b p))) : KGraph k (Vertex Q P H q) := by
  classical
  exact
    { edges := Finset.univ.biUnion (fun e : Occurrence hq b type hb =>
        (G e.1).edges.image (fun f => f.image (occurrenceVertex b type e.1 e.2.1 e.2.2.val)))
      uniform := by
        intro f hf
        obtain ⟨e, _, he⟩ := mem_biUnion.mp hf
        obtain ⟨source, hsource, himage⟩ := mem_image.mp he
        rw [← himage, card_image_of_injective _
          (occurrenceVertex_injective b type e.1 e.2.1 e.2.2.val)]
        exact (G e.1).uniform source hsource }

def embedding (hq : 0 < q) (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (G : ∀ p, KGraph k (Fin (b p)))
    (p : P) (s : SlotAssignment (type p) H q) (r : Row Q P H q)
    (hr : r ∈ rows hq b type hb p s) : KGraph.Embedding (G p) (graph hq b type hb G) where
  toFun := occurrenceVertex b type p s r
  injective := occurrenceVertex_injective b type p s r
  map_edge := by
    intro f hf
    classical
    exact mem_biUnion.mpr ⟨⟨p, s, ⟨r, hr⟩⟩, mem_univ _, mem_image.mpr ⟨f, hf, rfl⟩⟩

@[simp] theorem embedding_apply (hq : 0 < q) (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (G : ∀ p, KGraph k (Fin (b p)))
    (p : P) (s : SlotAssignment (type p) H q) (r : Row Q P H q)
    (hr : r ∈ rows hq b type hb p s) (i : Fin (b p)) :
    embedding hq b type hb G p s r hr i = occurrenceVertex b type p s r i := rfl

/-- A uniform finite construction for every actual finite list of typed
graphs, retaining isolated vertices and repeated type occurrences. -/
theorem exists_color_matching_embeddings (hq : 0 < q)
    (b : P → ℕ) (type : ∀ p, Fin (b p) → Q) (hb : ∀ p, b p ≤ H)
    (G : ∀ p, KGraph k (Fin (b p))) (σ : Vertex Q P H q → Fin q) :
    ∃ τ : Q → Fin q, ∀ p : P,
      ∃ φ : KGraph.Embedding (G p) (graph hq b type hb G),
        ∀ i : Fin (b p), (φ i).1 = type p i ∧ σ (φ i) = τ (type p i) := by
  obtain ⟨τ, hτ⟩ := exists_matching_pattern_rows hq b type hb σ
  refine ⟨τ, ?_⟩
  intro p
  obtain ⟨s, r, hr, hcolor⟩ := hτ p
  exact ⟨embedding hq b type hb G p s r hr, fun i => ⟨rfl, hcolor i⟩⟩

end SingletonTransfer.TypedPattern
