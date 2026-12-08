module

public import SingletonTransfer.Structure.CancellativeStabilityK4
public import SingletonTransfer.Structure.GraphTriangleCore

/-!
# The two actual color types inside each common-neighbour core

A reference triangle in the union of three actual hypergraph links has
three distinct anchor colors. Each common-neighbour core then splits into
the normal and flipped color patterns. These are explicit finite sets;
their independence and the missing-pair obstruction are proved from
cancellation, not included as fields of the reference configuration.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Structure
attribute [local instance] Classical.propDecidable

def nextTripleColor (i : Fin 3) : Fin 3 := ![1, 2, 0] i
def prevTripleColor (i : Fin 3) : Fin 3 := ![2, 0, 1] i

theorem nextTripleColor_ne (i : Fin 3) : nextTripleColor i ≠ i := by
  fin_cases i <;> decide

theorem prevTripleColor_ne (i : Fin 3) : prevTripleColor i ≠ i := by
  fin_cases i <;> decide

theorem nextTripleColor_ne_prev (i : Fin 3) : nextTripleColor i ≠ prevTripleColor i := by
  fin_cases i <;> decide

theorem tripleColor_other {i j : Fin 3} (hji : j ≠ i) :
    j = nextTripleColor i ∨ j = prevTripleColor i := by
  fin_cases i <;> fin_cases j <;> simp_all [nextTripleColor, prevTripleColor]

theorem tripleColor_two_orders {i l m : Fin 3} (hli : l ≠ i) (hmi : m ≠ i) (hlm : l ≠ m) :
    (l = nextTripleColor i ∧ m = prevTripleColor i) ∨
      (l = prevTripleColor i ∧ m = nextTripleColor i) := by
  fin_cases i <;> fin_cases l <;> fin_cases m <;>
    simp_all [nextTripleColor, prevTripleColor]

theorem exists_third_tripleColor (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

universe u
variable {V : Type u} [DecidableEq V]

/-- Actual anchor edge and actual rainbow reference triangle; no structural
or approximation conclusion is stored in this finite configuration. -/
structure CancellativeColorFrame (H : KGraph 3 V) where
  anchor : Fin 3 ↪ V
  reference : Fin 3 ↪ V
  anchorEdge : tupleEdge anchor ∈ H.edges
  referenceColor (i : Fin 3) :
    (H.tripleLink (anchor i)).Adj (reference (nextTripleColor i))
      (reference (prevTripleColor i))

namespace CancellativeColorFrame

variable {H : KGraph 3 V} (F : CancellativeColorFrame H)

def graph : SimpleGraph V := H.tripleLinkUnion (tupleEdge F.anchor)

@[simp] theorem graph_adj_iff (x y : V) :
    F.graph.Adj x y ↔ ∃ i : Fin 3, (H.tripleLink (F.anchor i)).Adj x y := by
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨i, rfl⟩ := mem_tupleEdge.mp ha
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    exact ⟨F.anchor i, mem_tupleEdge.mpr ⟨i, rfl⟩, h⟩

theorem reference_adj (i : Fin 3) :
    F.graph.Adj (F.reference (nextTripleColor i)) (F.reference (prevTripleColor i)) :=
  (F.graph_adj_iff _ _).mpr ⟨i, F.referenceColor i⟩

theorem reference_adj_of_ne {i j : Fin 3} (hij : i ≠ j) :
    F.graph.Adj (F.reference i) (F.reference j) := by
  have h0 := F.reference_adj 0
  have h1 := F.reference_adj 1
  have h2 := F.reference_adj 2
  simp only [nextTripleColor, prevTripleColor, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h0 h1 h2
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (hij rfl).elim
    | exact h0
    | exact h1
    | exact h2
    | exact h0.symm
    | exact h1.symm
    | exact h2.symm

theorem color_unique (hH : H.Cancellative) {i j : Fin 3} {x y : V}
    (hi : (H.tripleLink (F.anchor i)).Adj x y)
    (hj : (H.tripleLink (F.anchor j)).Adj x y) : i = j := by
  by_contra hij
  obtain ⟨z, hz⟩ := H.exists_completion_of_mem_three_edge F.anchorEdge
    (mem_tupleEdge.mpr ⟨i, rfl⟩) (mem_tupleEdge.mpr ⟨j, rfl⟩)
    (fun he => hij (F.anchor.injective he))
  exact hH.completions_not_covered ((triple_mem_rotate H (F.anchor i) x y).mp hi)
    ((triple_mem_rotate H (F.anchor j) x y).mp hj) z hz

section Parts

/-- The actual common-neighbour core, restricted to an arbitrary retained set. -/
def corePart (R : Finset V) (i : Fin 3) : Finset V :=
  R.filter fun x => F.graph.Adj x (F.reference (nextTripleColor i)) ∧
    F.graph.Adj x (F.reference (prevTripleColor i))

def normalPart (R : Finset V) (i : Fin 3) : Finset V :=
  R.filter fun x =>
    (H.tripleLink (F.anchor (prevTripleColor i))).Adj x (F.reference (nextTripleColor i)) ∧
    (H.tripleLink (F.anchor (nextTripleColor i))).Adj x (F.reference (prevTripleColor i))

def flippedPart (R : Finset V) (i : Fin 3) : Finset V :=
  R.filter fun x =>
    (H.tripleLink (F.anchor (nextTripleColor i))).Adj x (F.reference (nextTripleColor i)) ∧
    (H.tripleLink (F.anchor (prevTripleColor i))).Adj x (F.reference (prevTripleColor i))

@[simp] theorem mem_corePart (R : Finset V) (i : Fin 3) (x : V) :
    x ∈ F.corePart R i ↔ x ∈ R ∧
      F.graph.Adj x (F.reference (nextTripleColor i)) ∧
      F.graph.Adj x (F.reference (prevTripleColor i)) := Finset.mem_filter

@[simp] theorem mem_normalPart (R : Finset V) (i : Fin 3) (x : V) :
    x ∈ F.normalPart R i ↔ x ∈ R ∧
      (H.tripleLink (F.anchor (prevTripleColor i))).Adj x (F.reference (nextTripleColor i)) ∧
      (H.tripleLink (F.anchor (nextTripleColor i))).Adj x (F.reference (prevTripleColor i)) :=
  Finset.mem_filter

@[simp] theorem mem_flippedPart (R : Finset V) (i : Fin 3) (x : V) :
    x ∈ F.flippedPart R i ↔ x ∈ R ∧
      (H.tripleLink (F.anchor (nextTripleColor i))).Adj x (F.reference (nextTripleColor i)) ∧
      (H.tripleLink (F.anchor (prevTripleColor i))).Adj x (F.reference (prevTripleColor i)) :=
  Finset.mem_filter

theorem normalPart_subset_corePart (R : Finset V) (i : Fin 3) :
    F.normalPart R i ⊆ F.corePart R i := by
  intro x hx
  obtain ⟨hx, h1, h2⟩ := (F.mem_normalPart R i x).mp hx
  exact (F.mem_corePart R i x).mpr ⟨hx,
    (F.graph_adj_iff _ _).mpr ⟨_, h1⟩, (F.graph_adj_iff _ _).mpr ⟨_, h2⟩⟩

theorem flippedPart_subset_corePart (R : Finset V) (i : Fin 3) :
    F.flippedPart R i ⊆ F.corePart R i := by
  intro x hx
  obtain ⟨hx, h1, h2⟩ := (F.mem_flippedPart R i x).mp hx
  exact (F.mem_corePart R i x).mpr ⟨hx,
    (F.graph_adj_iff _ _).mpr ⟨_, h1⟩, (F.graph_adj_iff _ _).mpr ⟨_, h2⟩⟩

/-- There are exactly the normal and flipped patterns in each core. -/
theorem corePart_eq_normal_union_flipped (hH : H.Cancellative) (R : Finset V) (i : Fin 3) :
    F.corePart R i = F.normalPart R i ∪ F.flippedPart R i := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨hxR, hxn, hxp⟩ := (F.mem_corePart R i x).mp hx
    obtain ⟨l, hl⟩ := (F.graph_adj_iff _ _).mp hxn
    obtain ⟨m, hm⟩ := (F.graph_adj_iff _ _).mp hxp
    have hli : l ≠ i := by
      intro he
      exact hH.tripleLink_triangle_colors_ne (tupleEdge F.anchor) hl.symm
        (F.referenceColor i) hxp (congrArg F.anchor he)
    have hmi : m ≠ i := by
      intro he
      exact hH.tripleLink_triangle_colors_ne (tupleEdge F.anchor) hm.symm
        (F.referenceColor i).symm hxn (congrArg F.anchor he)
    have hlm : l ≠ m := by
      intro he
      exact hH.tripleLink_triangle_colors_ne (tupleEdge F.anchor) hl hm
        (F.reference_adj i) (congrArg F.anchor he)
    rcases tripleColor_two_orders hli hmi hlm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_union_right _ ((F.mem_flippedPart R i x).mpr ⟨hxR, hl, hm⟩)
    · exact Finset.mem_union_left _ ((F.mem_normalPart R i x).mpr ⟨hxR, hl, hm⟩)
  · exact Finset.union_subset (F.normalPart_subset_corePart R i) (F.flippedPart_subset_corePart R i)

theorem normalPart_disjoint_flippedPart (hH : H.Cancellative) (R : Finset V) (i : Fin 3) :
    Disjoint (F.normalPart R i) (F.flippedPart R i) := by
  apply Finset.disjoint_left.mpr
  intro x hn hf
  have hn' := ((F.mem_normalPart R i x).mp hn).2.1
  have hf' := ((F.mem_flippedPart R i x).mp hf).2.1
  exact (nextTripleColor_ne_prev i) (F.color_unique hH hf' hn')

theorem flippedPart_color (R : Finset V) {i j : Fin 3} {x : V}
    (hx : x ∈ F.flippedPart R i) (hji : j ≠ i) :
    (H.tripleLink (F.anchor j)).Adj x (F.reference j) := by
  obtain ⟨_, hn, hp⟩ := (F.mem_flippedPart R i x).mp hx
  rcases tripleColor_other hji with rfl | rfl
  · exact hn
  · exact hp

theorem normalPart_color (R : Finset V) {i j k : Fin 3} {x : V}
    (hx : x ∈ F.normalPart R i) (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) :
    (H.tripleLink (F.anchor k)).Adj x (F.reference j) := by
  obtain ⟨_, hn, hp⟩ := (F.mem_normalPart R i x).mp hx
  rcases tripleColor_two_orders hji hki hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hn
  · exact hp

/-- Points of one normal color type never occur together in a hyperedge. -/
theorem normalPart_pair_not_covered (hH : H.Cancellative) (R : Finset V) (i : Fin 3)
    {x y : V} (hx : x ∈ F.normalPart R i) (hy : y ∈ F.normalPart R i) (z : V) :
    {x, y, z} ∉ H.edges := by
  exact hH.completions_not_covered ((F.mem_normalPart R i x).mp hx).2.1.symm
    ((F.mem_normalPart R i y).mp hy).2.1.symm z

/-- The same strong independence holds for one flipped color type. -/
theorem flippedPart_pair_not_covered (hH : H.Cancellative) (R : Finset V) (i : Fin 3)
    {x y : V} (hx : x ∈ F.flippedPart R i) (hy : y ∈ F.flippedPart R i) (z : V) :
    {x, y, z} ∉ H.edges := by
  exact hH.completions_not_covered ((F.mem_flippedPart R i x).mp hx).2.1.symm
    ((F.mem_flippedPart R i y).mp hy).2.1.symm z

/-- Flipped types from different core parts have no union-graph edges between them. -/
theorem flippedParts_not_adj (hH : H.Cancellative) (R : Finset V) {i j : Fin 3}
    {x y : V} (hx : x ∈ F.flippedPart R i) (hy : y ∈ F.flippedPart R j) :
    ¬ F.graph.Adj x y := by
  obtain ⟨k, hki, hkj⟩ := exists_third_tripleColor i j
  exact hH.tripleLink_no_two_color_triangle (tupleEdge F.anchor)
    (F.flippedPart_color R hx hki).symm (F.flippedPart_color R hy hkj).symm

theorem corePart_adj_other (R : Finset V) {i j : Fin 3} {x : V}
    (hx : x ∈ F.corePart R i) (hji : j ≠ i) : F.graph.Adj x (F.reference j) := by
  obtain ⟨_, hn, hp⟩ := (F.mem_corePart R i x).mp hx
  rcases tripleColor_other hji with rfl | rfl
  · exact hn
  · exact hp

theorem coreParts_disjoint (h4 : F.graph.CliqueFree 4) (R : Finset V) {i j : Fin 3}
    (hij : i ≠ j) : Disjoint (F.corePart R i) (F.corePart R j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have ha (k : Fin 3) : F.graph.Adj x (F.reference k) := by
    by_cases hki : k = i
    · subst k
      exact F.corePart_adj_other R hy hij
    · exact F.corePart_adj_other R hx hki
  exact k4Free_not_adj_triangle F.graph h4
    (F.reference_adj_of_ne (i := 0) (j := 1) (by decide))
    (F.reference_adj_of_ne (i := 0) (j := 2) (by decide))
    (F.reference_adj_of_ne (i := 1) (j := 2) (by decide))
    (ha 0).symm (ha 1).symm (ha 2).symm

/-- The only remaining same-part hyperedges force a missing ordinary pair.
This is the pointwise obstruction used for the finite edit count. -/
theorem mixed_same_core_edge_forces_missing_pair (hH : H.Cancellative)
    (R : Finset V) {i j : Fin 3} (hij : i ≠ j) {p q r : V}
    (hp : p ∈ F.flippedPart R i) (hq : q ∈ F.normalPart R i)
    (hr : r ∈ F.normalPart R j) (hpqr : {p, q, r} ∈ H.edges) :
    ¬ F.graph.Adj q r := by
  obtain ⟨k, hki, hkj⟩ := exists_third_tripleColor i j
  have hpk := F.flippedPart_color R hp hki
  have hqk := F.normalPart_color R hq hki hij.symm hkj
  have hrk := F.normalPart_color R hr hkj hij hki
  intro hqr
  obtain ⟨l, hl⟩ := (F.graph_adj_iff q r).mp hqr
  have hli : l ≠ i := by
    intro he
    exact hH.tripleLink_triangle_colors_ne (tupleEdge F.anchor) hl.symm hrk
      ((F.graph_adj_iff _ _).mpr ⟨j, hqk⟩) (congrArg F.anchor he)
  have hlj : l ≠ j := by
    intro he
    exact hH.tripleLink_triangle_colors_ne (tupleEdge F.anchor) hl hqk
      ((F.graph_adj_iff _ _).mpr ⟨i, hrk⟩) (congrArg F.anchor he)
  have hlk : l = k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
  subst l
  exact hH.completions_not_covered ((triple_mem_rotate H (F.anchor k) q r).mp hl)
    ((triple_mem_rotate H p q r).mp hpqr) (F.reference k) hpk

end Parts
end CancellativeColorFrame
end SingletonTransfer.KGraph
