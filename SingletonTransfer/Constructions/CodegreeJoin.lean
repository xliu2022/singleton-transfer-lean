module

public import SingletonTransfer.Hypergraph.Relation
public import SingletonTransfer.Hypergraph.Codegree
public import SingletonTransfer.Transforms.Psi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The codegree join

The data part carries `G`. There are `q` additional independent parts, each
of size `t`. Every triple meeting at least two parts is an edge.
This is the join used for the lower bound in Theorem 4.25.
-/

@[expose] public section

namespace SingletonTransfer

universe u
variable {V : Type u} [DecidableEq V] [Fintype V]

abbrev JoinVertex (V : Type u) (q t : ℕ) := V ⊕ (Fin q × Fin t)

namespace CodegreeJoin

def relation (G : ThreeGraph V) {q t : ℕ}
    (x y z : JoinVertex V q t) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    match x,y,z with
    | .inl a,.inl b,.inl c => G.Edge a b c
    | .inr a,.inr b,.inr c => ¬ (a.1 = b.1 ∧ b.1 = c.1)
    | _,_,_ => True

instance (G : ThreeGraph V) {q t : ℕ} :
    DecidablePred (fun r : JoinVertex V q t × JoinVertex V q t × JoinVertex V q t =>
      relation G r.1 r.2.1 r.2.2) := by
  intro ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> dsimp [relation] <;> infer_instance

omit [Fintype V] in
theorem relation_distinct (G : ThreeGraph V) {q t : ℕ}
    {x y z : JoinVertex V q t} (h : relation G x y z) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := ⟨h.1,h.2.1,h.2.2.1⟩

omit [Fintype V] in
theorem relation_swap (G : ThreeGraph V) {q t : ℕ}
    (x y z : JoinVertex V q t) : relation G x y z ↔ relation G y x z := by
  cases x <;> cases y <;> cases z <;>
    dsimp [relation]
  all_goals try rw [ThreeGraph.edge_swap_left]
  all_goals aesop

omit [Fintype V] in
theorem relation_rotate (G : ThreeGraph V) {q t : ℕ}
    (x y z : JoinVertex V q t) : relation G x y z ↔ relation G y z x := by
  cases x <;> cases y <;> cases z <;>
    dsimp [relation]
  all_goals try rw [ThreeGraph.edge_rotate]
  all_goals aesop

def graph (G : ThreeGraph V) (q t : ℕ) : ThreeGraph (JoinVertex V q t) :=
  ThreeGraph.ofRelation (relation G) (relation_distinct G)

theorem edge_iff (G : ThreeGraph V) {q t : ℕ} (x y z : JoinVertex V q t) :
    (graph G q t).Edge x y z ↔ relation G x y z :=
  ThreeGraph.edge_ofRelation_iff _ (relation_distinct G) (relation_swap G)
    (relation_rotate G) x y z

@[simp] theorem edge_data (G : ThreeGraph V) {q t : ℕ} (x y z : V) :
    (graph G q t).Edge (.inl x) (.inl y) (.inl z) ↔ G.Edge x y z := by
  rw [edge_iff]
  simp only [relation, ne_eq, Sum.inl.injEq]
  exact ⟨fun h => h.2.2.2, fun h =>
    ⟨(ThreeGraph.edge_distinct h).1,(ThreeGraph.edge_distinct h).2.1,
      (ThreeGraph.edge_distinct h).2.2,h⟩⟩

@[simp] theorem edge_data_data_root (G : ThreeGraph V) {q t : ℕ}
    (x y : V) (z : Fin q × Fin t) :
    (graph G q t).Edge (.inl x) (.inl y) (.inr z) ↔ x ≠ y := by
  simp [edge_iff,relation]

@[simp] theorem edge_data_root_root (G : ThreeGraph V) {q t : ℕ}
    (x : V) (y z : Fin q × Fin t) :
    (graph G q t).Edge (.inl x) (.inr y) (.inr z) ↔ y ≠ z := by
  simp [edge_iff,relation]

@[simp] theorem edge_roots (G : ThreeGraph V) {q t : ℕ}
    (x y z : Fin q × Fin t) :
    (graph G q t).Edge (.inr x) (.inr y) (.inr z) ↔
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬ (x.1 = y.1 ∧ y.1 = z.1) := by
  simp [edge_iff,relation]

open ThreeGraph

omit [DecidableEq V] in
@[simp] theorem vertex_card (q t : ℕ) :
    Fintype.card (JoinVertex V q t) = Fintype.card V + q * t := by
  simp [JoinVertex]

theorem neighbors_data_data (G : ThreeGraph V) {q t : ℕ} {x y : V} (hxy : x ≠ y) :
    (graph G q t).neighbors (.inl x) (.inl y) =
      (G.neighbors x y).disjSum (Finset.univ : Finset (Fin q × Fin t)) := by
  ext z
  cases z <;> simp [hxy]

theorem codegree_data_data (G : ThreeGraph V) {q t : ℕ} {x y : V} (hxy : x ≠ y) :
    (graph G q t).codegree (.inl x) (.inl y) = G.codegree x y + q * t := by
  simp [codegree,neighbors_data_data G hxy]

theorem neighbors_data_root (G : ThreeGraph V) {q t : ℕ}
    (x : V) (y : Fin q × Fin t) :
    (graph G q t).neighbors (.inl x) (.inr y) =
      Finset.univ \ {(.inl x : JoinVertex V q t), .inr y} := by
  ext z
  cases z with
  | inl z =>
    rw [mem_neighbors,ThreeGraph.edge_swap_right,edge_data_data_root]
    simp [ne_comm]
  | inr z => simp [ne_comm]

theorem codegree_data_root (G : ThreeGraph V) {q t : ℕ}
    (x : V) (y : Fin q × Fin t) :
    (graph G q t).codegree (.inl x) (.inr y) = Fintype.card V + q * t - 2 := by
  rw [codegree,neighbors_data_root]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

theorem neighbors_root_root_same (G : ThreeGraph V) {q t : ℕ}
    {x y : Fin q × Fin t} (hxy : x ≠ y) (hi : x.1 = y.1) :
    (graph G q t).neighbors (.inr x) (.inr y) =
      (Finset.univ : Finset V).disjSum
        ((Finset.univ.erase x.1) ×ˢ (Finset.univ : Finset (Fin t))) := by
  ext z
  cases z with
  | inl z =>
    rw [mem_neighbors,← ThreeGraph.edge_rotate,edge_data_root_root]
    simp [hxy]
  | inr z =>
    simp only [mem_neighbors,edge_roots,Finset.inr_mem_disjSum,Finset.mem_product,
      Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · rintro ⟨_,_,_,h⟩
      exact fun hz => h ⟨hi,hi.symm.trans hz.symm⟩
    · intro hz
      refine ⟨hxy,?_,?_,?_⟩
      · intro he; exact hz (congrArg Prod.fst he.symm)
      · intro he; exact hz ((congrArg Prod.fst he.symm).trans hi.symm)
      · rintro ⟨_,he⟩
        exact hz (he.symm.trans hi.symm)

theorem codegree_root_root_same (G : ThreeGraph V) {q t : ℕ}
    {x y : Fin q × Fin t} (hxy : x ≠ y) (hi : x.1 = y.1) :
    (graph G q t).codegree (.inr x) (.inr y) = Fintype.card V + (q - 1) * t := by
  simp [codegree,neighbors_root_root_same G hxy hi,Finset.card_erase_of_mem]

theorem neighbors_root_root_diff (G : ThreeGraph V) {q t : ℕ}
    {x y : Fin q × Fin t} (hi : x.1 ≠ y.1) :
    (graph G q t).neighbors (.inr x) (.inr y) =
      Finset.univ \ {(.inr x : JoinVertex V q t), .inr y} := by
  have hxy : x ≠ y := fun h => hi (congrArg Prod.fst h)
  ext z
  cases z with
  | inl z =>
    rw [mem_neighbors,← ThreeGraph.edge_rotate,edge_data_root_root]
    simp [hxy]
  | inr z => simp [hxy,hi,ne_comm,and_comm]

theorem codegree_root_root_diff (G : ThreeGraph V) {q t : ℕ}
    {x y : Fin q × Fin t} (hi : x.1 ≠ y.1) :
    (graph G q t).codegree (.inr x) (.inr y) = Fintype.card V + q * t - 2 := by
  have hxy : x ≠ y := fun h => hi (congrArg Prod.fst h)
  rw [codegree,neighbors_root_root_diff G hi,
    Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [hxy]

/-- Three pair types give the complete finite minimum-codegree estimate. -/
theorem hasMinCodegree (G : ThreeGraph V) (q t : ℕ) {d b : ℝ}
    (hG : G.HasMinCodegree d)
    (hdata : b ≤ d + (q : ℝ) * t)
    (hsame : b ≤ (Fintype.card V : ℝ) + (q : ℝ) * t - t)
    (hdiff : b ≤ (Fintype.card V : ℝ) + (q : ℝ) * t - 2) :
    (graph G q t).HasMinCodegree b := by
  intro x y hxy
  have hn2 : 2 ≤ Fintype.card V + q * t := by
    have h := (graph G q t).codegree_add_two_le_card hxy
    rw [vertex_card] at h
    omega
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have h : x ≠ y := by simpa using hxy
      rw [codegree_data_data G h, Nat.cast_add, Nat.cast_mul]
      have hc := hG x y h
      linarith
    | inr y =>
      rw [codegree_data_root, Nat.cast_sub hn2, Nat.cast_add, Nat.cast_mul]
      exact hdiff
  | inr x =>
    cases y with
    | inl y =>
      have hc : (graph G q t).codegree (.inr x) (.inl y) =
          (graph G q t).codegree (.inl y) (.inr x) := by
        unfold codegree neighbors
        simp only [ThreeGraph.edge_swap_left]
      rw [hc,codegree_data_root,Nat.cast_sub hn2,Nat.cast_add,Nat.cast_mul]
      exact hdiff
    | inr y =>
      have h : x ≠ y := by simpa using hxy
      by_cases hi : x.1 = y.1
      · have hq : 1 ≤ q := by have h := x.1.isLt; omega
        rw [codegree_root_root_same G h hi, Nat.cast_add, Nat.cast_mul,
          Nat.cast_sub hq, Nat.cast_one]
        nlinarith [hsame]
      · rw [codegree_root_root_diff G hi,Nat.cast_sub hn2,Nat.cast_add,Nat.cast_mul]
        exact hdiff

/-- Rounding each independent part down loses at most two in the absolute codegree. -/
theorem hasMinCodegree_rounded (G : ThreeGraph V) (q t : ℕ) {a : ℝ}
    (_ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hG : G.HasMinCodegree (a * Fintype.card V))
    (ht_upper : (t : ℝ) ≤ (1 - a) * Fintype.card V)
    (ht_lower : (1 - a) * Fintype.card V - 1 ≤ (t : ℝ)) :
    (graph G q t).HasMinCodegree
      (psi q a * Fintype.card (JoinVertex V q t) - 2) := by
  have hden := psi_denominator_pos q ha1
  have hx := sub_nonneg.mpr ha1
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hm : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hmass : (0 : ℝ) ≤ (Fintype.card V : ℝ) + (q : ℝ) * t := by positivity
  rw [vertex_card,Nat.cast_add,Nat.cast_mul]
  apply hasMinCodegree G q t hG
  · have hround : (q : ℝ) * (1 - a) * ((1 - a) * Fintype.card V - t) ≤
        (q : ℝ) * (1 - a) := by
      have hh := mul_le_mul_of_nonneg_left
        (show (1 - a) * Fintype.card V - t ≤ 1 by linarith)
        (mul_nonneg hq hx)
      simpa only [mul_one] using hh
    have hbound : (1 - a) * Fintype.card V - 1 ≤
        (1 - a) * ((Fintype.card V : ℝ) + (q : ℝ) * t) /
          (1 + (q : ℝ) * (1 - a)) := by
      apply (le_div_iff₀ hden).mpr
      nlinarith [hround]
    unfold psi
    rw [sub_mul,one_mul,div_mul_eq_mul_div]
    nlinarith [hbound]
  · have hbound : (t : ℝ) ≤
        (1 - a) * ((Fintype.card V : ℝ) + (q : ℝ) * t) /
          (1 + (q : ℝ) * (1 - a)) := by
      apply (le_div_iff₀ hden).mpr
      nlinarith [ht_upper]
    unfold psi
    rw [sub_mul,one_mul,div_mul_eq_mul_div]
    linarith
  · have h := mul_le_mul_of_nonneg_right (psi_le_one q ha1) hmass
    simpa only [one_mul] using sub_le_sub_right h 2

/-- A canonical choice of the common independent-part size. -/
theorem hasMinCodegree_floor (G : ThreeGraph V) (q : ℕ) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hG : G.HasMinCodegree (a * Fintype.card V)) :
    (graph G q ⌊(1 - a) * Fintype.card V⌋₊).HasMinCodegree
      (psi q a * Fintype.card (JoinVertex V q ⌊(1 - a) * Fintype.card V⌋₊) - 2) := by
  apply hasMinCodegree_rounded G q _ ha0 ha1 hG
  · exact Nat.floor_le (mul_nonneg (sub_nonneg.mpr ha1) (Nat.cast_nonneg _))
  · exact (Nat.sub_one_lt_floor _).le

end CodegreeJoin
end SingletonTransfer
