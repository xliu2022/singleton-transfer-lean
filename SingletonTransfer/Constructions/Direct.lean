module

public import SingletonTransfer.Hypergraph.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases

/-!
# The direct root-and-attachment construction

This is the finite construction `D_q(F)` from Theorem 4.25 of the paper.
Root pairs are represented once, in increasing order of their root indices.
The ambient sum type records all vertices, including isolated vertices.
-/

@[expose] public section

namespace SingletonTransfer
namespace Direct

open ThreeGraph

universe u v w

abbrev Root (V : Type u) (r : ℕ) := Fin r × V

/-- A cross-root pair, with its root indices in increasing order. -/
abbrev CrossPair (V : Type u) (r : ℕ) :=
  {p : Root V r × Root V r // p.1.1 < p.2.1}

/-- Vertices of one step of the construction. -/
abbrev AttachVertex (V : Type u) (W : Type v) (r : ℕ) :=
  Root V r ⊕ (CrossPair V r × W)

variable {V : Type u} {W : Type v} {U : Type w}
  [DecidableEq V] [DecidableEq W] [DecidableEq U]

/-- Cache the elementary equality decision for the tagged vertex type. -/
instance attachVertexDecidableEq (r : ℕ) : DecidableEq (AttachVertex V W r) :=
  inferInstanceAs (DecidableEq (Sum (Fin r × V) (CrossPair V r × W)))

/-- The injection of one root copy. -/
def rootMap (r : ℕ) (i : Fin r) : V ↪ AttachVertex V W r where
  toFun v := Sum.inl (i, v)
  inj' := by intro x y h; exact (Prod.mk.inj (Sum.inl.inj h)).2

/-- The injection of the child attached to one cross-root pair. -/
def childMap (r : ℕ) (p : CrossPair V r) : W ↪ AttachVertex V W r where
  toFun w := Sum.inr (p, w)
  inj' := by intro x y h; exact (Prod.mk.inj (Sum.inr.inj h)).2

omit [DecidableEq V] [DecidableEq W] in
@[simp] theorem rootMap_apply (r : ℕ) (i : Fin r) (x : V) :
    rootMap (W := W) r i x = Sum.inl (i, x) := rfl

omit [DecidableEq V] [DecidableEq W] in
@[simp] theorem childMap_apply (r : ℕ) (p : CrossPair V r) (x : W) :
    childMap r p x = Sum.inr (p, x) := rfl

/-- An edge joining a root pair to a vertex of its attached child. -/
def bridge (r : ℕ) (p : CrossPair V r) (x : W) : Finset (AttachVertex V W r) :=
  {Sum.inl p.val.1, Sum.inl p.val.2, Sum.inr (p, x)}

theorem bridge_card (r : ℕ) (p : CrossPair V r) (x : W) :
    (bridge r p x).card = 3 := by
  apply Finset.card_triple_eq_three_iff.mpr
  refine ⟨?_, by simp, by simp⟩
  intro h
  have hi : p.val.1.1 = p.val.2.1 := congrArg Prod.fst (Sum.inl.inj h)
  exact (ne_of_lt p.property) hi

/-- The exact one-step graph: root edges, child edges, and bridge edges. -/
def gadget [Fintype V] [Fintype W] (F : ThreeGraph V) (C : ThreeGraph W) (r : ℕ) :
    ThreeGraph (AttachVertex V W r) where
  edges :=
    (Finset.univ.biUnion fun i : Fin r => F.edges.image (fun e : Finset V => (e.map (rootMap (W := W) r i) : Finset (AttachVertex V W r)))) ∪
    (Finset.univ.biUnion fun p : CrossPair V r => C.edges.image (fun e : Finset W => (e.map (childMap (V := V) r p) : Finset (AttachVertex V W r)))) ∪
    (Finset.univ.biUnion fun p : CrossPair V r => (Finset.univ : Finset W).image (bridge r p))
  uniform := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨i, _, he⟩ := Finset.mem_biUnion.mp he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        simpa using F.uniform e' he'
      · obtain ⟨p, _, he⟩ := Finset.mem_biUnion.mp he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        simpa using C.uniform e' he'
    · obtain ⟨p, _, he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
      exact bridge_card r p x

def rootEmbedding [Fintype V] [Fintype W]
    (F : ThreeGraph V) (C : ThreeGraph W) (r : ℕ) (i : Fin r) :
    ThreeGraph.Embedding F (gadget F C r) where
  toFun := rootMap r i
  injective := (rootMap r i).injective
  map_edge := by
    intro x y z h
    unfold ThreeGraph.Edge gadget
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ i, ?_⟩
    exact Finset.mem_image.mpr ⟨{x,y,z}, h, by simp⟩

def childEmbedding [Fintype V] [Fintype W]
    (F : ThreeGraph V) (C : ThreeGraph W) (r : ℕ) (p : CrossPair V r) :
    ThreeGraph.Embedding C (gadget F C r) where
  toFun := childMap r p
  injective := (childMap r p).injective
  map_edge := by
    intro x y z h
    unfold ThreeGraph.Edge gadget
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨p, Finset.mem_univ p, ?_⟩
    exact Finset.mem_image.mpr ⟨{x,y,z}, h, by simp⟩

@[simp] theorem rootEmbedding_apply [Fintype V] [Fintype W]
    (F : ThreeGraph V) (C : ThreeGraph W) (r : ℕ) (i : Fin r) (x : V) :
    rootEmbedding F C r i x = Sum.inl (i, x) := rfl

@[simp] theorem childEmbedding_apply [Fintype V] [Fintype W]
    (F : ThreeGraph V) (C : ThreeGraph W) (r : ℕ) (p : CrossPair V r) (x : W) :
    childEmbedding F C r p x = Sum.inr (p, x) := rfl

theorem bridge_edge [Fintype V] [Fintype W]
    (F : ThreeGraph V) (C : ThreeGraph W) (r : ℕ) (p : CrossPair V r) (x : W) :
    (gadget F C r).Edge (Sum.inl p.val.1) (Sum.inl p.val.2) (Sum.inr (p,x)) := by
  unfold ThreeGraph.Edge gadget
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  exact ⟨p, Finset.mem_univ p, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩

/-- Gluing compatible root and child maps gives an embedding of the gadget. -/
def gadgetEmbedding [Fintype V] [Fintype W]
    (F : ThreeGraph V) (C : ThreeGraph W) (H : ThreeGraph U) (r : ℕ)
    (f : AttachVertex V W r → U) (hf : Function.Injective f)
    (hroot : ∀ i : Fin r, ∀ {x y z : V}, F.Edge x y z →
      H.Edge (f (Sum.inl (i,x))) (f (Sum.inl (i,y))) (f (Sum.inl (i,z))))
    (hchild : ∀ p : CrossPair V r, ∀ {x y z : W}, C.Edge x y z →
      H.Edge (f (Sum.inr (p,x))) (f (Sum.inr (p,y))) (f (Sum.inr (p,z))))
    (hbridge : ∀ (p : CrossPair V r) (x : W),
      H.Edge (f (Sum.inl p.val.1)) (f (Sum.inl p.val.2)) (f (Sum.inr (p,x)))) :
    ThreeGraph.Embedding (gadget F C r) H where
  toFun := f
  injective := hf
  map_edge := by
    intro x y z he
    suffices h : ({x,y,z} : Finset (AttachVertex V W r)).image f ∈ H.edges by
      simpa only [ThreeGraph.Edge, Finset.image_insert, Finset.image_singleton] using h
    unfold ThreeGraph.Edge gadget at he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
        obtain ⟨e,he,hmap⟩ := Finset.mem_image.mp he
        rw [← hmap]
        obtain ⟨a,b,c,rfl,hedge⟩ := ThreeGraph.mem_edges_iff.mp he
        simpa only [Finset.map_insert, Finset.map_singleton, Finset.image_insert,
          Finset.image_singleton, rootMap_apply, ThreeGraph.Edge] using hroot i hedge
      · obtain ⟨p,_,he⟩ := Finset.mem_biUnion.mp he
        obtain ⟨e,he,hmap⟩ := Finset.mem_image.mp he
        rw [← hmap]
        obtain ⟨a,b,c,rfl,hedge⟩ := ThreeGraph.mem_edges_iff.mp he
        simpa only [Finset.map_insert, Finset.map_singleton, Finset.image_insert,
          Finset.image_singleton, childMap_apply, ThreeGraph.Edge] using hchild p hedge
    · obtain ⟨p,_,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨v,_,hmap⟩ := Finset.mem_image.mp he
      rw [← hmap]
      simpa only [bridge, Finset.image_insert, Finset.image_singleton, ThreeGraph.Edge]
        using hbridge p v

/-- The vertex type of `D_q(F)` depends only on `q` and the original vertices. -/
def Vertex (V : Type u) : ℕ → Type u
  | 0 => V
  | q + 1 => AttachVertex V (Vertex V q) (q + 2)

instance vertexDecidableEq (q : ℕ) : DecidableEq (Vertex V q) := by
  induction q with
  | zero => exact inferInstanceAs (DecidableEq V)
  | succ q ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (AttachVertex V (Vertex V q) (q+2)))

instance vertexFintype [Fintype V] (q : ℕ) : Fintype (Vertex V q) := by
  induction q with
  | zero => exact inferInstanceAs (Fintype V)
  | succ q ih =>
    letI := ih
    exact inferInstanceAs (Fintype (AttachVertex V (Vertex V q) (q+2)))

/-- The computable graph `D_q(F)`. -/
def graph [Fintype V] (F : ThreeGraph V) : (q : ℕ) → ThreeGraph (Vertex V q)
  | 0 => F
  | q + 1 => gadget F (graph F q) (q+2)

@[simp] theorem graph_zero [Fintype V] (F : ThreeGraph V) : graph F 0 = F := rfl

@[simp] theorem graph_succ [Fintype V] (F : ThreeGraph V) (q : ℕ) :
    graph F (q+1) = gadget F (graph F q) (q+2) := rfl

/-- Every stage retains a copy of the original forbidden graph. -/
def baseEmbedding [Fintype V] (F : ThreeGraph V) :
    (q : ℕ) → ThreeGraph.Embedding F (graph F q)
  | 0 => ThreeGraph.Embedding.refl F
  | q+1 => rootEmbedding F (graph F q) (q+2) ⟨0, Nat.zero_lt_succ (q+1)⟩

theorem graph_edges_nonempty [Fintype V] (F : ThreeGraph V) (q : ℕ)
    (hF : F.edges.Nonempty) : (graph F q).edges.Nonempty := by
  obtain ⟨e,he⟩ := hF
  exact ⟨e.image (baseEmbedding F q), (baseEmbedding F q).map_mem_edges he⟩

/-- Separate the ordered pair of root indices from its two original vertices. -/
def crossPairEquiv (r : ℕ) :
    CrossPair V r ≃ ({ij : Fin r × Fin r // ij.1 < ij.2} × (V × V)) where
  toFun p := (⟨(p.val.1.1,p.val.2.1),p.property⟩,(p.val.1.2,p.val.2.2))
  invFun p := ⟨((p.1.val.1,p.2.1),(p.1.val.2,p.2.2)),p.1.property⟩
  left_inv := by rintro ⟨⟨⟨i,x⟩,⟨j,y⟩⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨⟨i,j⟩,h⟩,⟨x,y⟩⟩; rfl

omit [DecidableEq V] in
theorem crossPair_card [Fintype V] (r : ℕ) :
    Fintype.card (CrossPair V r) = r.choose 2 * Fintype.card V ^ 2 := by
  have hindices : Fintype.card {ij : Fin r × Fin r // ij.1 < ij.2} = r.choose 2 := by
    rw [Fintype.card_subtype]
    simpa using Fintype.card_product_filter_lt (α := Fin r)
  rw [Fintype.card_congr (crossPairEquiv (V := V) r), Fintype.card_prod,
    hindices, Fintype.card_prod, pow_two]

omit [DecidableEq V] in
@[simp] theorem vertex_card_zero [Fintype V] :
    Fintype.card (Vertex V 0) = Fintype.card V := rfl

omit [DecidableEq V] in
/-- The vertex recurrence in the paper, for the actual recursively constructed type. -/
theorem vertex_card_succ [Fintype V] (q : ℕ) :
    Fintype.card (Vertex V (q+1)) =
      (q+2) * Fintype.card V +
      (q+2).choose 2 * Fintype.card V ^ 2 * Fintype.card (Vertex V q) := by
  change Fintype.card (AttachVertex V (Vertex V q) (q+2)) = _
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_prod, crossPair_card]

/-- A partition into independent named parts and an `F`-free data part.
The data part has color `none`; named independent parts have colors `some c`.
The last field states exactly that no injective copy of `F` lies in the data part.
-/
structure JoinPartition (F : ThreeGraph V) (G : ThreeGraph W) (C : Type w) where
  color : W → Option C
  independent : ∀ (a : C) {x y z}, color x = some a → color y = some a →
    color z = some a → ¬ G.Edge x y z
  data_free : ∀ f : ThreeGraph.Embedding F G, ∃ x, color (f x) ≠ none

/-- Pulling a partition back along an injective copy. -/
def JoinPartition.comap {F : ThreeGraph V} {G : ThreeGraph W} {H : ThreeGraph U}
    {C : Type*} (P : JoinPartition F G C) (f : ThreeGraph.Embedding H G) :
    JoinPartition F H C where
  color := P.color ∘ f
  independent := by
    intro a x y z hx hy hz h
    exact P.independent a hx hy hz (f.map_edge h)
  data_free g := P.data_free (f.comp g)

/-- Removing a color that does not occur. -/
def omitColor {X : Type*} {C : Type*} (a : C) (c : X → Option C)
    (h : ∀ x, c x ≠ some a) (x : X) : Option {b : C // b ≠ a} :=
  (c x).attachWith (· ≠ a) (by
    intro b hb hab
    exact h x (hb.trans (congrArg some hab)))

@[simp] theorem omitColor_map {X : Type*} {C : Type*} (a : C) (c : X → Option C)
    (h : ∀ x, c x ≠ some a) (x : X) :
    Option.map Subtype.val (omitColor a c h x) = c x := by
  exact Option.unattach_attachWith

/-- The finite obstruction underlying the lower bound in Theorem 4.25. -/
theorem no_joinPartition [Fintype V] (F : ThreeGraph V) (q : ℕ)
    (C : Type w) [Fintype C] [DecidableEq C] (hc : Fintype.card C = q) :
    IsEmpty (JoinPartition F (graph F q) C) := by
  induction q generalizing C with
  | zero =>
    constructor
    intro P
    obtain ⟨x, hx⟩ := P.data_free (ThreeGraph.Embedding.refl F)
    have hempty : IsEmpty C := Fintype.card_eq_zero_iff.mp hc
    cases hcx : P.color x with
    | none => exact hx hcx
    | some a => exact hempty.false a
  | succ q ih =>
    constructor
    intro P
    have hroot : ∀ i : Fin (q+2), ∃ x : V, ∃ a : C,
        P.color (Sum.inl (i,x)) = some a := by
      intro i
      obtain ⟨x, hx⟩ := P.data_free (rootEmbedding F (graph F q) (q+2) i)
      cases hcx : P.color (Sum.inl (i,x)) with
      | none => exact False.elim (hx hcx)
      | some a => exact ⟨x, a, hcx⟩
    choose x a hxa using hroot
    have hcard : Fintype.card C < Fintype.card (Fin (q+2)) := by
      simp [hc]
    obtain ⟨i,j,hij,ha⟩ := Fintype.exists_ne_map_eq_of_card_lt a hcard
    have hp : ∃ p : CrossPair V (q+2), ∃ b : C,
        P.color (Sum.inl p.val.1) = some b ∧
        P.color (Sum.inl p.val.2) = some b := by
      rcases lt_or_gt_of_ne hij with hij' | hji'
      · refine ⟨⟨((i,x i),(j,x j)),hij'⟩,a i,hxa i,?_⟩
        simpa [ha] using hxa j
      · refine ⟨⟨((j,x j),(i,x i)),hji'⟩,a i,?_,hxa i⟩
        simpa [ha] using hxa j
    obtain ⟨p,b,hleft,hright⟩ := hp
    let c : Vertex V q → Option C := fun v => P.color (Sum.inr (p,v))
    have hcavoid : ∀ v, c v ≠ some b := by
      intro v hv
      exact P.independent b hleft hright hv
        (bridge_edge F (graph F q) (q+2) p v)
    let c' := omitColor b c hcavoid
    have hc' : Fintype.card {a : C // a ≠ b} = q := by
      simp [Fintype.card_subtype_compl, hc]
    have P' : JoinPartition F (graph F q) {a : C // a ≠ b} := {
      color := c'
      independent := by
        intro a u v w hu hv hw hedge
        have hu' : c u = some a.val := by
          simpa [c', hu] using (omitColor_map b c hcavoid u).symm
        have hv' : c v = some a.val := by
          simpa [c', hv] using (omitColor_map b c hcavoid v).symm
        have hw' : c w = some a.val := by
          simpa [c', hw] using (omitColor_map b c hcavoid w).symm
        exact P.independent a.val hu' hv' hw'
          ((childEmbedding F (graph F q) (q+2) p).map_edge hedge)
      data_free := by
        intro f
        obtain ⟨v,hv⟩ := P.data_free ((childEmbedding F (graph F q) (q+2) p).comp f)
        refine ⟨v, ?_⟩
        intro hn
        apply hv
        have hm := omitColor_map b c hcavoid (f v)
        change c' (f v) = none at hn
        rw [show omitColor b c hcavoid (f v) = none from hn] at hm
        exact hm.symm
    }
    exact (ih {a : C // a ≠ b} hc').false P'

/-- Every graph with the indicated join partition avoids `D_q(F)`. -/
theorem free_of_joinPartition [Fintype V] (F : ThreeGraph V) (G : ThreeGraph W)
    (q : ℕ) (C : Type*) [Fintype C] [DecidableEq C]
    (hc : Fintype.card C = q) (P : JoinPartition F G C) : G.Free (graph F q) := by
  rintro ⟨f⟩
  exact (no_joinPartition F q C hc).false (P.comap f)

end Direct
end SingletonTransfer
