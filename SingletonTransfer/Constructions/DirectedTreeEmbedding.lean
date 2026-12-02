module

public import SingletonTransfer.Constructions.DirectedTree
public import SingletonTransfer.Palette.GreedyFamily

/-! Gluing actual disjoint roots and actual disjoint children, preserving all tuple positions. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.DirectedTree

open Palette

universe u v
variable {f : ℕ} {ι : Type u} {V : Type v} [DecidableEq V]
  (F : ι → Palette 3 (Fin f)) (G : Palette 3 V)

def rootImage (c : Fin 2 → Σ i, Embedding (F i) G) : Finset V :=
  Finset.univ.image fun p : Fin 2 × Fin f => (c p.1).2 p.2

def embeddingOfRootsAndChildren (c : Fin 2 → Σ i, Embedding (F i) G)
    (hc : Function.Injective (fun p : Fin 2 × Fin f => (c p.1).2 p.2))
    (b : Fin f × Fin f → Σ i, Embedding (F i) G)
    (hb : Function.Injective (fun p : (Fin f × Fin f) × Fin f => (b p.1).2 p.2))
    (havoid : ∀ p v, (b p).2 v ∉ rootImage F G c)
    (hspoke : ∀ p v, ![(c 0).2 p.1,(c 1).2 p.2,(b p).2 v] ∈ G.tuples) :
    Embedding (relation F (Sum.elim (fun i => (c i).1) (fun p => (b p).1))) G where
  toFun := Sum.elim (fun p => (c p.1).2 p.2) (fun p => (b p.1).2 p.2)
  injective := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (hc h)
      | inr y => exact (havoid y.1 y.2 (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,h⟩)).elim
    | inr x =>
      cases y with
      | inl y => exact (havoid x.1 x.2 (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,h.symm⟩)).elim
      | inr y => exact congrArg Sum.inr (hb h)
  map_tuple := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · rcases Finset.mem_union.mp ht with ht | ht
      · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
        obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hi
        exact (c i).2.map_tuple s hs
      · obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp ht
        obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
        exact (b p).2.map_tuple s hs
    · obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
      convert hspoke p v using 1
      funext j
      fin_cases j <;> rfl

theorem exists_embedding_of_roots (c : Fin 2 → Σ i, Embedding (F i) G)
    (hc : Function.Injective (fun p : Fin 2 × Fin f => (c p.1).2 p.2))
    (extend : ∀ p : Fin f × Fin f, ∀ S : Finset V, S.card ≤ f*f*f →
      ∃ b : Σ i, Embedding (F i) G, (∀ v, b.2 v ∉ rootImage F G c) ∧
        (∀ v, ![(c 0).2 p.1,(c 1).2 p.2,b.2 v] ∈ G.tuples) ∧ ∀ v, b.2 v ∉ S) :
    ∃ σ : Component f → ι, Nonempty (Embedding (relation F σ) G) := by
  obtain ⟨b,hb,hbinj⟩ := exists_disjoint_family_embeddings F G (Fin f × Fin f)
    (fun p b => (∀ v, b.2 v ∉ rootImage F G c) ∧
      ∀ v, ![(c 0).2 p.1,(c 1).2 p.2,b.2 v] ∈ G.tuples) (by
        intro p S hS
        obtain ⟨b,hroot,hspoke,havoid⟩ := extend p S
          (by simpa only [Fintype.card_prod,Fintype.card_fin] using hS)
        exact ⟨b,⟨hroot,hspoke⟩,havoid⟩)
  exact ⟨Sum.elim (fun i => (c i).1) (fun p => (b p).1),
    ⟨embeddingOfRootsAndChildren F G c hc b hbinj (fun p => (hb p).1) (fun p => (hb p).2)⟩⟩

end SingletonTransfer.DirectedTree
