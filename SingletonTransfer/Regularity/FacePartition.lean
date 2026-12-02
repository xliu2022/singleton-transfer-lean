module

public import SingletonTransfer.Reduced.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Labelled face partitions and their polyads

An element of `LocalVertices V X` chooses one actual vertex in every cluster
indexed by `X`.  A face partition labels these choices on each `(k - 1)`-face.
On a `k`-face, the labels of all restrictions form a profile.  The fibers of
this map are exactly the clique cells of the corresponding polyads.

The profiles index a disjoint cover, including any empty fibers.  In particular,
surjectivity of the individual face partitions does not assert that every
polyad has a clique.  The exact cardinality identities below retain the sizes
of all fibers; no equal-size hypothesis is hidden in the construction.
-/

@[expose] public section

namespace SingletonTransfer.Regularity

universe u v

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- One vertex in each of the indicated, pairwise distinct clusters. -/
abbrev LocalVertices {I : Type u} (V : I → Type v) (X : Finset I) :=
  ∀ i : X, V i.val

namespace LocalVertices

variable {I : Type u} {V : I → Type v} {X Y Z : Finset I}

/-- Restrict an actual crossing vertex assignment to a smaller index set. -/
def restrict (h : X ⊆ Y) (a : LocalVertices V Y) : LocalVertices V X :=
  fun i => a ⟨i.val, h i.property⟩

@[simp] theorem restrict_apply (h : X ⊆ Y) (a : LocalVertices V Y) (i : X) :
    restrict h a i = a ⟨i.val, h i.property⟩ := rfl

@[simp] theorem restrict_refl (a : LocalVertices V X) :
    restrict (Finset.Subset.refl X) a = a := rfl

@[simp] theorem restrict_restrict (hXY : X ⊆ Y) (hYZ : Y ⊆ Z)
    (a : LocalVertices V Z) :
    restrict hXY (restrict hYZ a) = restrict (hXY.trans hYZ) a := rfl

theorem card [∀ i, Fintype (V i)] (X : Finset I) :
    Fintype.card (LocalVertices V X) = ∏ i : X, Fintype.card (V i.val) := by
  simp only [LocalVertices, Fintype.card_pi]

/-- A crossing clique domain specified by actual `d`-face cells. -/
noncomputable def cliqueDomain [∀ i, Fintype (V i)] {d : ℕ}
    (S : ∀ X : Face d I, Finset (LocalVertices V X.val)) (Y : Finset I) :
    Finset (LocalVertices V Y) :=
  Finset.univ.filter fun a => ∀ X : Face d I, ∀ h : X.val ⊆ Y,
    restrict h a ∈ S X

@[simp] theorem mem_cliqueDomain [∀ i, Fintype (V i)] {d : ℕ}
    (S : ∀ X : Face d I, Finset (LocalVertices V X.val)) (Y : Finset I)
    (a : LocalVertices V Y) :
    a ∈ cliqueDomain S Y ↔ ∀ X : Face d I, ∀ h : X.val ⊆ Y,
      restrict h a ∈ S X := by
  simp only [cliqueDomain, Finset.mem_filter, Finset.mem_univ, true_and]

theorem cliqueDomain_mono [∀ i, Fintype (V i)] {d : ℕ}
    {S T : ∀ X : Face d I, Finset (LocalVertices V X.val)}
    (hST : ∀ X, S X ⊆ T X) (Y : Finset I) :
    cliqueDomain S Y ⊆ cliqueDomain T Y := by
  intro a ha
  rw [mem_cliqueDomain] at ha ⊢
  exact fun X h => hST X (ha X h)

end LocalVertices

/-- Nonempty labelled cells on every `(k - 1)`-face of the cluster indices. -/
structure FacePartition (k : ℕ) (I : Type u) [LinearOrder I]
    (V : I → Type v) where
  size : Face (k - 1) I → ℕ
  size_pos : ∀ X, 0 < size X
  label : ∀ X : Face (k - 1) I, LocalVertices V X.val → Fin (size X)
  label_surjective : ∀ X, Function.Surjective (label X)

namespace FacePartition

variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  (P : FacePartition k I V)

/-- The labels of all codimension-one faces of a fixed index edge. -/
abbrev Profile (e : Face k I) :=
  ∀ i : Fin k, Fin (P.size (KGraph.faceTuple e.val e.property i))

/-- The face labels arising from an actual crossing vertex assignment. -/
def profile (e : Face k I) (a : LocalVertices V e.val) : P.Profile e :=
  fun i => P.label (KGraph.faceTuple e.val e.property i)
    (LocalVertices.restrict (KGraph.faceTuple_subset e.val e.property i) a)

@[simp] theorem profile_apply (e : Face k I) (a : LocalVertices V e.val)
    (i : Fin k) :
    P.profile e a i = P.label (KGraph.faceTuple e.val e.property i)
      (LocalVertices.restrict (KGraph.faceTuple_subset e.val e.property i) a) := rfl

theorem profile_card (e : Face k I) :
    Fintype.card (P.Profile e) =
      ∏ i : Fin k, P.size (KGraph.faceTuple e.val e.property i) := by
  simp only [Profile, Fintype.card_pi, Fintype.card_fin]

section Finite

variable [∀ i, Fintype (V i)]

/-- The actual crossing cliques in a labelled polyad. -/
noncomputable def cell (e : Face k I) (p : P.Profile e) :
    Finset (LocalVertices V e.val) := by
  exact Finset.univ.filter fun a => P.profile e a = p

@[simp] theorem mem_cell (e : Face k I) (p : P.Profile e)
    (a : LocalVertices V e.val) : a ∈ P.cell e p ↔ P.profile e a = p := by
  simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The polyad cell is the intersection of its prescribed face cells. -/
theorem mem_cell_iff (e : Face k I) (p : P.Profile e)
    (a : LocalVertices V e.val) :
    a ∈ P.cell e p ↔ ∀ i : Fin k,
      P.label (KGraph.faceTuple e.val e.property i)
        (LocalVertices.restrict (KGraph.faceTuple_subset e.val e.property i) a) = p i := by
  rw [mem_cell]
  exact funext_iff

theorem cell_disjoint (e : Face k I) {p q : P.Profile e} (hpq : p ≠ q) :
    Disjoint (P.cell e p) (P.cell e q) := by
  apply Finset.disjoint_left.mpr
  intro a hap haq
  exact hpq ((P.mem_cell e p a).mp hap |>.symm.trans ((P.mem_cell e q a).mp haq))

theorem biUnion_cell (e : Face k I) :
    Finset.univ.biUnion (P.cell e) = Finset.univ := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_cell]
  exact ⟨fun _ => trivial, fun _ => ⟨P.profile e a, rfl⟩⟩

theorem existsUnique_cell (e : Face k I) (a : LocalVertices V e.val) :
    ∃! p : P.Profile e, a ∈ P.cell e p := by
  refine ⟨P.profile e a, (P.mem_cell e _ a).mpr rfl, ?_⟩
  intro q hq
  exact ((P.mem_cell e q a).mp hq).symm

/-- Exact aggregation of the sizes of all labelled polyads. -/
theorem sum_card_cell (e : Face k I) :
    ∑ p : P.Profile e, (P.cell e p).card = Fintype.card (LocalVertices V e.val) := by
  simpa only [cell, Finset.mem_univ, Finset.filter_true, Finset.card_univ] using
    Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (LocalVertices V e.val)) Finset.univ (P.profile e)

omit [∀ i, Fintype (V i)] in
/-- The edges in a polyad, represented on actual crossing vertex assignments. -/
noncomputable def cellEdges (e : Face k I) (H : Finset (LocalVertices V e.val))
    (p : P.Profile e) : Finset (LocalVertices V e.val) := by
  exact H.filter fun a => P.profile e a = p

@[simp] theorem mem_cellEdges (e : Face k I) (H : Finset (LocalVertices V e.val))
    (p : P.Profile e) (a : LocalVertices V e.val) :
    a ∈ P.cellEdges e H p ↔ a ∈ H ∧ a ∈ P.cell e p := by
  simp only [cellEdges, Finset.mem_filter, mem_cell]

theorem cellEdges_eq_inter (e : Face k I) (H : Finset (LocalVertices V e.val))
    (p : P.Profile e) : P.cellEdges e H p = H ∩ P.cell e p := by
  ext a
  simp only [mem_cellEdges, Finset.mem_inter]

theorem card_cellEdges_le (e : Face k I) (H : Finset (LocalVertices V e.val))
    (p : P.Profile e) : (P.cellEdges e H p).card ≤ (P.cell e p).card := by
  apply Finset.card_le_card
  intro a ha
  exact ((P.mem_cellEdges e H p a).mp ha).2

omit [∀ i, Fintype (V i)] in
theorem cellEdges_mono (e : Face k I) {H Ω : Finset (LocalVertices V e.val)}
    (hH : H ⊆ Ω) (p : P.Profile e) : P.cellEdges e H p ⊆ P.cellEdges e Ω p := by
  intro a ha
  exact Finset.mem_filter.mpr ⟨hH (Finset.mem_filter.mp ha).1,
    (Finset.mem_filter.mp ha).2⟩

omit [∀ i, Fintype (V i)] in
theorem card_cellEdges_mono (e : Face k I) {H Ω : Finset (LocalVertices V e.val)}
    (hH : H ⊆ Ω) (p : P.Profile e) :
    (P.cellEdges e H p).card ≤ (P.cellEdges e Ω p).card :=
  Finset.card_le_card (P.cellEdges_mono e hH p)

omit [∀ i, Fintype (V i)] in
/-- Every actual edge is counted once, in the polyad determined by its faces. -/
theorem sum_card_cellEdges (e : Face k I) (H : Finset (LocalVertices V e.val)) :
    ∑ p : P.Profile e, (P.cellEdges e H p).card = H.card := by
  simpa only [cellEdges, Finset.mem_univ, Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter H Finset.univ (P.profile e)

theorem sum_cast_card_cell (e : Face k I) :
    ∑ p : P.Profile e, ((P.cell e p).card : ℝ) =
      (Fintype.card (LocalVertices V e.val) : ℝ) := by
  exact_mod_cast P.sum_card_cell e

omit [∀ i, Fintype (V i)] in
theorem sum_cast_card_cellEdges (e : Face k I)
    (H : Finset (LocalVertices V e.val)) :
    ∑ p : P.Profile e, ((P.cellEdges e H p).card : ℝ) = (H.card : ℝ) := by
  exact_mod_cast P.sum_card_cellEdges e H

end Finite
end FacePartition

end SingletonTransfer.Regularity
