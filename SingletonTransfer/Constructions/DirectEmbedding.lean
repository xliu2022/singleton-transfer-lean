module

public import SingletonTransfer.Constructions.Direct
public import SingletonTransfer.Hypergraph.Greedy

/-!
# The finite embedding step for the direct construction

All choices in the greedy embedding argument are made explicitly.  A root
extension avoids previously used vertices, and a child extension lies in a
specified pair-neighborhood and avoids all roots and earlier children.
-/

@[expose] public section

namespace SingletonTransfer.Direct

open ThreeGraph

universe u v w
variable {V : Type u} {W : Type v} {U : Type w}
  [DecidableEq V] [DecidableEq W] [DecidableEq U]
  [Fintype V] [Fintype W]

/-- The finite extension properties needed to embed one complete gadget. -/
theorem embeds_of_extensions (F : ThreeGraph V) (C : ThreeGraph W)
    (G : ThreeGraph U) (r : ℕ)
    (roots : ∀ S : Finset U, S.card ≤ r * Fintype.card V →
      ∃ f : Embedding F G, ∀ x, f x ∉ S)
    (children : ∀ x y : U, x ≠ y → ∀ S : Finset U,
      S.card ≤ r * Fintype.card V + Fintype.card (CrossPair V r) * Fintype.card W →
      ∃ f : Embedding C G, ∀ z, G.Edge x y (f z) ∧ f z ∉ S) :
    Nonempty (Embedding (gadget F C r) G) := by
  classical
  obtain ⟨a, _, ha⟩ := exists_disjoint_embeddings F G r (fun _ _ => True) (by
    intro i S hS
    obtain ⟨f, hf⟩ := roots S hS
    exact ⟨f, trivial, hf⟩)
  let used : Finset U := Finset.univ.image (fun p : Root V r => a p.1 p.2)
  have hused : used.card ≤ r * Fintype.card V := by
    calc
      used.card ≤ Fintype.card (Root V r) :=
        (Finset.card_image_le).trans_eq Finset.card_univ
      _ = _ := by simp [Root]
  have pair_ne (p : CrossPair V r) : a p.val.1.1 p.val.1.2 ≠ a p.val.2.1 p.val.2.2 := by
    intro he
    have hp := ha he
    exact (ne_of_lt p.property) (congrArg Prod.fst hp)
  let P (p : CrossPair V r) (f : Embedding C G) : Prop :=
    ∀ z, G.Edge (a p.val.1.1 p.val.1.2) (a p.val.2.1 p.val.2.2) (f z) ∧ f z ∉ used
  obtain ⟨b, hb, hbinj⟩ := exists_disjoint_embeddings_indexed C G (CrossPair V r) P (by
    intro p S hS
    have htotal : (S ∪ used).card ≤
        r * Fintype.card V + Fintype.card (CrossPair V r) * Fintype.card W := by
      calc
        (S ∪ used).card ≤ S.card + used.card := Finset.card_union_le _ _
        _ ≤ _ := by omega
    obtain ⟨f, hf⟩ := children _ _ (pair_ne p) (S ∪ used) htotal
    refine ⟨f, ?_, ?_⟩
    · intro z
      exact ⟨(hf z).1, fun hz => (hf z).2 (Finset.mem_union_right S hz)⟩
    · intro z hz
      exact (hf z).2 (Finset.mem_union_left used hz))
  let f : AttachVertex V W r → U := Sum.elim (fun p => a p.1 p.2) (fun p => b p.1 p.2)
  have hf : Function.Injective f := by
    intro x y he
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (ha he)
      | inr y =>
        exfalso
        apply (hb y.1 y.2).2
        change a x.1 x.2 = b y.1 y.2 at he
        rw [← he]
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    | inr x =>
      cases y with
      | inl y =>
        exfalso
        apply (hb x.1 x.2).2
        change b x.1 x.2 = a y.1 y.2 at he
        rw [he]
        exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩
      | inr y => exact congrArg Sum.inr (hbinj he)
  exact ⟨gadgetEmbedding F C G r f hf
    (fun i {_ _ _} h => (a i).map_edge h)
    (fun p {_ _ _} h => (b p).map_edge h)
    (fun p z => (hb p z).1)⟩

end SingletonTransfer.Direct
