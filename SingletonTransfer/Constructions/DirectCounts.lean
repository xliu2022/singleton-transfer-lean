module

public import SingletonTransfer.Constructions.Direct
public import Mathlib.Tactic.Ring

/-!
# Exact edge counts of the direct construction

Every edge is uniquely a root edge, a child edge, or a bridge edge.  The proof
constructs this finite bijection for the actual edge set of the gadget.
-/

@[expose] public section

namespace SingletonTransfer.Direct

open ThreeGraph

universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]

private def rootEdge (F : ThreeGraph V) (r : ℕ) (p : Fin r × ↥F.edges) :
    Finset (AttachVertex V W r) := p.2.val.map (rootMap r p.1)

private def childEdge (C : ThreeGraph W) (r : ℕ) (p : CrossPair V r × ↥C.edges) :
    Finset (AttachVertex V W r) := p.2.val.map (childMap r p.1)

private theorem edge_nonempty {A : Type*} [DecidableEq A] (G : ThreeGraph A)
    (e : ↥G.edges) : e.val.Nonempty := by
  apply Finset.card_pos.mp
  rw [G.uniform e.val e.property]
  decide

omit [DecidableEq W] in
private theorem rootEdge_injective (F : ThreeGraph V) (r : ℕ) :
    Function.Injective (rootEdge (W := W) F r) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  change e.val.map (rootMap r i) = f.val.map (rootMap r j) at h
  obtain ⟨x,hx⟩ := edge_nonempty F e
  have hmem : rootMap (W := W) r i x ∈ f.val.map (rootMap r j) := by
    rw [← h]
    exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hmem
  have hji : j = i := congrArg Prod.fst (Sum.inl.inj hy)
  subst j
  have hef : e = f := Subtype.ext ((Finset.map_injective (rootMap r i)) h)
  cases hef
  rfl

omit [DecidableEq V] in
private theorem childEdge_injective (C : ThreeGraph W) (r : ℕ) :
    Function.Injective (childEdge (V := V) C r) := by
  rintro ⟨p,e⟩ ⟨q,f⟩ h
  change e.val.map (childMap r p) = f.val.map (childMap r q) at h
  obtain ⟨x,hx⟩ := edge_nonempty C e
  have hmem : childMap (V := V) r p x ∈ f.val.map (childMap r q) := by
    rw [← h]
    exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hmem
  have hqp : q = p := congrArg Prod.fst (Sum.inr.inj hy)
  subst q
  have hef : e = f := Subtype.ext ((Finset.map_injective (childMap r p)) h)
  cases hef
  rfl

private theorem bridge_injective (r : ℕ) :
    Function.Injective (fun p : CrossPair V r × W => bridge r p.1 p.2) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ h
  dsimp only at h
  have hmem : (Sum.inr (p,x) : AttachVertex V W r) ∈ bridge r q y := by
    rw [← h]
    simp [bridge]
  simpa [bridge] using hmem

private theorem rootEdge_ne_childEdge (F : ThreeGraph V) (C : ThreeGraph W)
    (r : ℕ) (p : Fin r × ↥F.edges) (q : CrossPair V r × ↥C.edges) :
    rootEdge F r p ≠ childEdge C r q := by
  intro h
  obtain ⟨x,hx⟩ := edge_nonempty F p.2
  have hmem : rootMap (W := W) r p.1 x ∈ childEdge C r q := by
    rw [← h]
    exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hmem
  cases hy

private theorem rootEdge_ne_bridge (F : ThreeGraph V) (r : ℕ)
    (p : Fin r × ↥F.edges) (q : CrossPair V r × W) :
    rootEdge F r p ≠ bridge r q.1 q.2 := by
  intro h
  have hmem : (Sum.inr q : AttachVertex V W r) ∈ rootEdge F r p := by
    rw [h]
    simp [bridge]
  obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hmem
  cases hy

private theorem childEdge_ne_bridge (C : ThreeGraph W) (r : ℕ)
    (p : CrossPair V r × ↥C.edges) (q : CrossPair V r × W) :
    childEdge C r p ≠ bridge r q.1 q.2 := by
  intro h
  have hmem : (Sum.inl q.1.val.1 : AttachVertex V W r) ∈ childEdge C r p := by
    rw [h]
    simp [bridge]
  obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hmem
  cases hy

private abbrev EdgeIndex (F : ThreeGraph V) (C : ThreeGraph W) (r : ℕ) :=
  (Fin r × ↥F.edges) ⊕ ((CrossPair V r × ↥C.edges) ⊕ (CrossPair V r × W))

private def indexedEdge (F : ThreeGraph V) (C : ThreeGraph W) (r : ℕ) :
    EdgeIndex F C r → Finset (AttachVertex V W r)
  | .inl p => rootEdge F r p
  | .inr (.inl p) => childEdge C r p
  | .inr (.inr p) => bridge r p.1 p.2

private theorem indexedEdge_injective (F : ThreeGraph V) (C : ThreeGraph W) (r : ℕ) :
    Function.Injective (indexedEdge F C r) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (rootEdge_injective F r h)
    | inr y =>
      cases y with
      | inl y => exact False.elim (rootEdge_ne_childEdge F C r x y h)
      | inr y => exact False.elim (rootEdge_ne_bridge F r x y h)
  | inr x =>
    cases x with
    | inl x =>
      cases y with
      | inl y => exact False.elim (rootEdge_ne_childEdge F C r y x h.symm)
      | inr y =>
        cases y with
        | inl y => exact congrArg (Sum.inr ∘ Sum.inl) (childEdge_injective C r h)
        | inr y => exact False.elim (childEdge_ne_bridge C r x y h)
    | inr x =>
      cases y with
      | inl y => exact False.elim (rootEdge_ne_bridge F r y x h.symm)
      | inr y =>
        cases y with
        | inl y => exact False.elim (childEdge_ne_bridge C r y x h.symm)
        | inr y => exact congrArg (Sum.inr ∘ Sum.inr) (bridge_injective r h)

variable [Fintype V] [Fintype W]

private theorem indexedEdge_mem (F : ThreeGraph V) (C : ThreeGraph W) (r : ℕ)
    (p : EdgeIndex F C r) : indexedEdge F C r p ∈ (gadget F C r).edges := by
  cases p with
  | inl p =>
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    exact ⟨p.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨p.2.val,p.2.property,rfl⟩⟩
  | inr p =>
    cases p with
    | inl p =>
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨p.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨p.2.val,p.2.property,rfl⟩⟩
    | inr p =>
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨p.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨p.2,Finset.mem_univ _,rfl⟩⟩

private theorem indexedEdge_surjective (F : ThreeGraph V) (C : ThreeGraph W) (r : ℕ) :
    ∀ e ∈ (gadget F C r).edges, ∃ p, indexedEdge F C r p = e := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · rcases Finset.mem_union.mp he with he | he
    · obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨e',he',heq⟩ := Finset.mem_image.mp he
      exact ⟨.inl (i,⟨e',he'⟩),heq⟩
    · obtain ⟨p,_,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨e',he',heq⟩ := Finset.mem_image.mp he
      exact ⟨.inr (.inl (p,⟨e',he'⟩)),heq⟩
  · obtain ⟨p,_,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨x,_,heq⟩ := Finset.mem_image.mp he
    exact ⟨.inr (.inr (p,x)),heq⟩

/-- The exact edge-count formula for one step of the construction. -/
theorem gadget_edges_card (F : ThreeGraph V) (C : ThreeGraph W) (r : ℕ) :
    (gadget F C r).edges.card = r * F.edges.card +
      Fintype.card (CrossPair V r) * (C.edges.card + Fintype.card W) := by
  classical
  let f : EdgeIndex F C r → ↥(gadget F C r).edges :=
    fun p => ⟨indexedEdge F C r p,indexedEdge_mem F C r p⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q heq
      exact indexedEdge_injective F C r (congrArg Subtype.val heq)
    · intro e
      obtain ⟨p,hp⟩ := indexedEdge_surjective F C r e.val e.property
      exact ⟨p, Subtype.ext hp⟩
  have hc := Fintype.card_congr (Equiv.ofBijective f hf)
  simp only [EdgeIndex, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe] at hc
  simpa only [mul_add] using hc.symm

/-- The edge recurrence for the actual recursively constructed graph. -/
theorem graph_edges_card_succ (F : ThreeGraph V) (q : ℕ) :
    (graph F (q+1)).edges.card = (q+2) * F.edges.card +
      (q+2).choose 2 * Fintype.card V ^ 2 *
        ((graph F q).edges.card + Fintype.card (Vertex V q)) := by
  change (gadget F (graph F q) (q+2)).edges.card = _
  simpa only [crossPair_card] using gadget_edges_card F (graph F q) (q+2)

end SingletonTransfer.Direct
