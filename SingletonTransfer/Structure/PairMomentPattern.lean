module

public import SingletonTransfer.Structure.EditPairLink
public import SingletonTransfer.Structure.HomProfiles

/-!
# Finite test graphs for pair-degree mixed moments

Each occurrence of a pair degree receives its own fresh block of vertices.
The resulting object is an actual simple uniform hypergraph.  The counting
lemmas in this file retain every original vertex, including isolated ones.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

variable {m : ℕ} {U : Type u} {T : Type v} {V : Type w}
  [Fintype U] [Fintype T] [Fintype V]
  [DecidableEq U] [DecidableEq T] [DecidableEq V]

omit [Fintype U] [Fintype T] [DecidableEq U] [DecidableEq T] in
theorem mem_pairLink_tuple_iff (G : KGraph (m + 2) V) (x y : V)
    (t : Fin m → V) :
    t ∈ (pairLink G x y).toPalette.tuples ↔
      insert x (insert y (tupleEdge t)) ∈ G.edges := by
  rw [mem_toPalette, mem_pairLink]
  constructor
  · exact fun h => h.2.2.2
  · intro he
    have hc := G.uniform _ he
    have ht : (tupleEdge t).card ≤ m := by
      simpa only [tupleEdge, Finset.card_univ, Fintype.card_fin] using
        Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := t)
    have hyc := Finset.card_insert_le y (tupleEdge t)
    have hx : x ∉ insert y (tupleEdge t) := by
      intro hx
      rw [Finset.insert_eq_of_mem hx] at hc
      omega
    have hy : y ∉ tupleEdge t := by
      intro hy
      rw [Finset.insert_eq_of_mem hy] at hc
      have hxc := Finset.card_insert_le x (tupleEdge t)
      omega
    have hxs : x ∉ tupleEdge t := fun h => hx (Finset.mem_insert_of_mem h)
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy] at hc
    exact ⟨by omega, hxs, hy, he⟩

omit [Fintype U] [Fintype T] [DecidableEq U] [DecidableEq T] in
theorem pairLink_self_edges (G : KGraph (m + 2) V) (x : V) :
    (pairLink G x x).edges = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hcard, hx, _, he⟩ := (mem_pairLink G x x s).mp hs
  have hc := G.uniform _ he
  rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _),
    Finset.card_insert_of_notMem hx, hcard] at hc
  omega

omit [Fintype U] [Fintype T] [DecidableEq U] [DecidableEq T] in
theorem card_pairLink_toPalette_all (G : KGraph (m + 2) V) (x y : V) :
    (pairLink G x y).toPalette.tuples.card = m.factorial * pairCodegree G x y := by
  by_cases hxy : x = y
  · subst y
    rw [card_toPalette, pairLink_self_edges, Finset.card_empty, pairCodegree_self]
  · exact card_pairLink_toPalette G x y hxy

omit [Fintype V] [DecidableEq V] in
abbrev PairMomentVertex (U : Type u) (T : Type v) (m : ℕ) := U ⊕ (T × Fin m)

omit [Fintype V] [DecidableEq V] in
def pairMomentEdge (left right : T → U) (i : T) : Finset (PairMomentVertex U T m) :=
  insert (Sum.inl (left i)) (insert (Sum.inl (right i))
    (Finset.univ.image (fun j : Fin m => Sum.inr (i, j))))

omit [Fintype U] [Fintype T] [Fintype V] [DecidableEq V] in
theorem card_pairMomentEdge (left right : T → U) (hpair : ∀ i, left i ≠ right i)
    (i : T) : (pairMomentEdge (m := m) left right i).card = m + 2 := by
  have hi : Function.Injective (fun j : Fin m => (Sum.inr (i, j) : PairMomentVertex U T m)) := by
    intro j k h
    exact congrArg Prod.snd (Sum.inr.inj h)
  simp [pairMomentEdge, hpair i, Finset.card_image_of_injective _ hi]

omit [Fintype V] [DecidableEq V] in
/-- Attach one fresh completion block for every requested pair-degree factor. -/
def pairMomentPattern (A : KGraph (m + 2) U) (left right : T → U)
    (hpair : ∀ i, left i ≠ right i) : KGraph (m + 2) (PairMomentVertex U T m) where
  edges := A.edges.image (fun e => e.image Sum.inl) ∪
    Finset.univ.image (pairMomentEdge (m := m) left right)
  uniform := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · change e ∈ A.edges.image (fun s => s.image
        (Sum.inl : U → PairMomentVertex U T m)) at he
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.card_image_of_injective _ Sum.inl_injective]
      exact A.uniform _ hs
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact card_pairMomentEdge left right hpair i

omit [Fintype U] [Fintype V] [DecidableEq V] in
theorem mem_pairMomentPattern (A : KGraph (m + 2) U) (left right : T → U)
    (hpair : ∀ i, left i ≠ right i) (e : Finset (PairMomentVertex U T m)) :
    e ∈ (pairMomentPattern A left right hpair).edges ↔
      (∃ s ∈ A.edges, s.image Sum.inl = e) ∨
        ∃ i, pairMomentEdge left right i = e := by
  simp only [pairMomentPattern, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and]

omit [Fintype U] [Fintype T] [Fintype V] in
theorem image_pairMomentEdge (left right : T → U) (i : T)
    (f : PairMomentVertex U T m → V) :
    (pairMomentEdge left right i).image f =
      insert (f (Sum.inl (left i))) (insert (f (Sum.inl (right i)))
        (tupleEdge (fun j => f (Sum.inr (i, j))))) := by
  simp only [pairMomentEdge, Finset.image_insert, Finset.image_image, tupleEdge,
    Function.comp_def]

omit [Fintype T] [DecidableEq T] in
theorem mem_homFunctions_toPalette_iff {k : ℕ} (A : KGraph k U) (G : KGraph k V)
    (f : U → V) :
    f ∈ Palette.homFunctions A.toPalette G.toPalette ↔
      ∀ e ∈ A.edges, e.image f ∈ G.edges := by
  constructor
  · intro hf
    exact (Hom.ofPalette ⟨f, Palette.mem_homFunctions.mp hf⟩).map_edge
  · intro hf
    exact Palette.mem_homFunctions.mpr ((⟨f, hf⟩ : Hom A G).toPalette.map_tuple)

theorem mem_homFunctions_pairMomentPattern (A : KGraph (m + 2) U)
    (left right : T → U) (hpair : ∀ i, left i ≠ right i) (G : KGraph (m + 2) V)
    (f : PairMomentVertex U T m → V) :
    f ∈ Palette.homFunctions (pairMomentPattern A left right hpair).toPalette G.toPalette ↔
      (fun x => f (Sum.inl x)) ∈ Palette.homFunctions A.toPalette G.toPalette ∧
      ∀ i, (fun j => f (Sum.inr (i, j))) ∈
        (pairLink G (f (Sum.inl (left i))) (f (Sum.inl (right i)))).toPalette.tuples := by
  rw [mem_homFunctions_toPalette_iff, mem_homFunctions_toPalette_iff]
  constructor
  · intro hf
    constructor
    · intro e he
      have h := hf (e.image Sum.inl) ((mem_pairMomentPattern A left right hpair _).mpr
        (Or.inl ⟨e, he, rfl⟩))
      simpa only [Finset.image_image, Function.comp_def] using h
    · intro i
      rw [mem_pairLink_tuple_iff]
      have h := hf (pairMomentEdge left right i)
        ((mem_pairMomentPattern A left right hpair _).mpr (Or.inr ⟨i, rfl⟩))
      rwa [image_pairMomentEdge] at h
  · rintro ⟨hA, hp⟩ e he
    rcases (mem_pairMomentPattern A left right hpair _).mp he with
      ⟨s, hs, rfl⟩ | ⟨i, rfl⟩
    · simpa only [Finset.image_image, Function.comp_def] using hA s hs
    · rw [image_pairMomentEdge]
      exact (mem_pairLink_tuple_iff _ _ _ _).mp (hp i)

/-- A homomorphism of the enlarged graph is exactly an original
homomorphism together with one independent ordered completion per block. -/
def pairMomentHomEquiv (A : KGraph (m + 2) U) (left right : T → U)
    (hpair : ∀ i, left i ≠ right i) (G : KGraph (m + 2) V) :
    Palette.homFunctions (pairMomentPattern A left right hpair).toPalette G.toPalette ≃
      (Σ f : Palette.homFunctions A.toPalette G.toPalette,
        (i : T) → (pairLink G (f.val (left i)) (f.val (right i))).toPalette.tuples) where
  toFun f :=
    ⟨⟨fun x => f.val (Sum.inl x),
      ((mem_homFunctions_pairMomentPattern A left right hpair G f.val).mp f.property).1⟩,
      fun i => ⟨fun j => f.val (Sum.inr (i, j)),
        ((mem_homFunctions_pairMomentPattern A left right hpair G f.val).mp
          f.property).2 i⟩⟩
  invFun h :=
    ⟨Sum.elim h.1.val (fun ij => (h.2 ij.1).val ij.2),
      (mem_homFunctions_pairMomentPattern A left right hpair G _).mpr
        ⟨h.1.property, fun i => (h.2 i).property⟩⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext x
    cases x <;> rfl
  right_inv := by
    rintro ⟨f, h⟩
    rfl

/-- Exact finite count before any normalization or limiting argument. -/
theorem card_homFunctions_pairMomentPattern (A : KGraph (m + 2) U)
    (left right : T → U) (hpair : ∀ i, left i ≠ right i) (G : KGraph (m + 2) V) :
    (Palette.homFunctions (pairMomentPattern A left right hpair).toPalette G.toPalette).card =
      ∑ f ∈ Palette.homFunctions A.toPalette G.toPalette,
        ∏ i : T, m.factorial * pairCodegree G (f (left i)) (f (right i)) := by
  calc
    _ = Fintype.card (Σ f : Palette.homFunctions A.toPalette G.toPalette,
        (i : T) → (pairLink G (f.val (left i)) (f.val (right i))).toPalette.tuples) :=
      (Fintype.card_coe _).symm.trans
        (Fintype.card_congr (pairMomentHomEquiv A left right hpair G))
    _ = ∑ f : Palette.homFunctions A.toPalette G.toPalette,
        ∏ i : T, m.factorial * pairCodegree G (f.val (left i)) (f.val (right i)) := by
      simp only [Fintype.card_sigma, Fintype.card_pi, Fintype.card_coe,
        card_pairLink_toPalette_all]
    _ = _ := by
      exact Finset.sum_coe_sort (Palette.homFunctions A.toPalette G.toPalette)
        (fun f : U → V => ∏ i : T, m.factorial * pairCodegree G (f (left i)) (f (right i)))

end SingletonTransfer.KGraph
