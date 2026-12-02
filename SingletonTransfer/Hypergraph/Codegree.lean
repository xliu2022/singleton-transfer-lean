module

public import SingletonTransfer.Hypergraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Codegrees and induced subgraphs

`HasMinCodegree G d` uses an absolute real lower bound `d`. Thus the normalized
bound at least `a` is written `G.HasMinCodegree (a * Fintype.card V)`.
-/

@[expose] public section

namespace SingletonTransfer.ThreeGraph

universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W] [Fintype V]

def neighbors (G : ThreeGraph V) (x y : V) : Finset V :=
  Finset.univ.filter (fun z => G.Edge x y z)

@[simp] theorem mem_neighbors (G : ThreeGraph V) (x y z : V) :
    z ∈ G.neighbors x y ↔ G.Edge x y z := by simp [neighbors]

def codegree (G : ThreeGraph V) (x y : V) : ℕ := (G.neighbors x y).card

def HasMinCodegree (G : ThreeGraph V) (d : ℝ) : Prop :=
  ∀ x y, x ≠ y → d ≤ (G.codegree x y : ℝ)

theorem HasMinCodegree.mono {G : ThreeGraph V} {d e : ℝ}
    (hd : G.HasMinCodegree d) (hed : e ≤ d) : G.HasMinCodegree e :=
  fun x y hxy => hed.trans (hd x y hxy)

theorem hasMinCodegree_zero (G : ThreeGraph V) : G.HasMinCodegree 0 :=
  fun _ _ _ => Nat.cast_nonneg _

@[simp] theorem neighbors_empty (x y : V) : (empty V).neighbors x y = ∅ := by
  ext z
  simp

@[simp] theorem codegree_empty (x y : V) : (empty V).codegree x y = 0 := by
  simp [codegree]

@[simp] theorem neighbors_self (G : ThreeGraph V) (x : V) : G.neighbors x x = ∅ := by
  ext z
  simp

@[simp] theorem codegree_self (G : ThreeGraph V) (x : V) : G.codegree x x = 0 := by
  simp [codegree]

theorem codegree_le_card (G : ThreeGraph V) (x y : V) :
    G.codegree x y ≤ Fintype.card V := by
  exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_univ)

theorem neighbors_disjoint_pair (G : ThreeGraph V) (x y : V) :
    Disjoint (G.neighbors x y) {x, y} := by
  rw [Finset.disjoint_left]
  intro z hz hpair
  have h := edge_distinct ((mem_neighbors G x y z).mp hz)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
  rcases hpair with rfl | rfl
  · exact h.2.1 rfl
  · exact h.2.2 rfl

theorem codegree_add_two_le_card (G : ThreeGraph V) {x y : V} (hxy : x ≠ y) :
    G.codegree x y + 2 ≤ Fintype.card V := by
  have h := Finset.card_le_card (Finset.subset_univ (G.neighbors x y ∪ {x,y}))
  rw [Finset.card_union_of_disjoint (G.neighbors_disjoint_pair x y),
    Finset.card_pair hxy, Finset.card_univ] at h
  exact h

theorem neighbors_induce (G : ThreeGraph V) (S : Finset V) (x y : ↥S) :
    (G.induce S).neighbors x y = (G.neighbors x.val y.val).subtype (· ∈ S) := by
  ext z
  simp

theorem codegree_induce (G : ThreeGraph V) (S : Finset V) (x y : ↥S) :
    (G.induce S).codegree x y = ((G.neighbors x.val y.val) ∩ S).card := by
  simp only [codegree, neighbors_induce, Finset.card_subtype]
  congr 1

/-- Restricting to `S` loses at most the number of vertices outside `S`. -/
theorem codegree_le_induce_add (G : ThreeGraph V) (S : Finset V) (x y : ↥S) :
    G.codegree x.val y.val ≤
      (G.induce S).codegree x y + (Fintype.card V - S.card) := by
  rw [codegree_induce]
  have hout : (G.neighbors x.val y.val \ S).card ≤ Fintype.card V - S.card := by
    calc
      _ ≤ (Finset.univ \ S).card := Finset.card_le_card (by
        intro z hz
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at *
        exact hz.2)
      _ = _ := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  have hsum := Finset.card_inter_add_card_sdiff (G.neighbors x.val y.val) S
  unfold codegree
  omega

theorem codegree_le_induce_add_real (G : ThreeGraph V) (S : Finset V) (x y : ↥S) :
    (G.codegree x.val y.val : ℝ) ≤
      ((G.induce S).codegree x y : ℝ) + ((Fintype.card V : ℝ) - S.card) := by
  have hcard : S.card ≤ Fintype.card V := Finset.card_le_univ _
  have h := G.codegree_le_induce_add S x y
  exact_mod_cast h

/-- The minimum-codegree form of the induced-subgraph loss estimate. -/
theorem HasMinCodegree.induce {G : ThreeGraph V} {d : ℝ}
    (h : G.HasMinCodegree d) (S : Finset V) :
    (G.induce S).HasMinCodegree (d - ((Fintype.card V : ℝ) - S.card)) := by
  intro x y hxy
  have hval : x.val ≠ y.val := fun he => hxy (Subtype.ext he)
  have hbase := h x.val y.val hval
  have hrestrict := G.codegree_le_induce_add_real S x y
  linarith

section Relabel

variable [Fintype W]

theorem neighbors_relabel (G : ThreeGraph V) (e : V ≃ W) (x y : V) :
    (G.relabel e).neighbors (e x) (e y) = (G.neighbors x y).image e := by
  ext z
  obtain ⟨z, rfl⟩ := e.surjective z
  rw [mem_neighbors, edge_relabel]
  constructor
  · intro h
    exact Finset.mem_image.mpr ⟨z, (mem_neighbors G x y z).mpr h, rfl⟩
  · intro h
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp h
    have hwz := e.injective he
    subst w
    exact (mem_neighbors G x y z).mp hw

@[simp] theorem codegree_relabel (G : ThreeGraph V) (e : V ≃ W) (x y : V) :
    (G.relabel e).codegree (e x) (e y) = G.codegree x y := by
  rw [codegree, neighbors_relabel, Finset.card_image_of_injective _ e.injective]
  rfl

@[simp] theorem hasMinCodegree_relabel (G : ThreeGraph V) (e : V ≃ W) (d : ℝ) :
    (G.relabel e).HasMinCodegree d ↔ G.HasMinCodegree d := by
  constructor
  · intro h x y hxy
    have he := h (e x) (e y) (fun h => hxy (e.injective h))
    simpa using he
  · intro h x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    have he := h x y (fun h => hxy (congrArg e h))
    simpa using he

end Relabel

end SingletonTransfer.ThreeGraph
