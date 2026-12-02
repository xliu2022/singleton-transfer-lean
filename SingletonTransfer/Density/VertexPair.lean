module

public import SingletonTransfer.Hypergraph.SplitCoordinateTests
public import SingletonTransfer.Density.Test

/-!
# Actual vertex–pair density and its link-deficit formulation

The vertex–pair parameter is the coordinate-test density for one vertex
coordinate and the complementary ordered pair. For a fixed vertex set,
the worst pair test consists exactly of pairs whose link count falls
below the requested density. Summing these deficits eliminates the need
to union-bound over all pair relations in random constructions.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators
open TestSystem

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- Vertices in `A` completing the fixed complementary tuple to an edge. -/
def splitLink (G : KGraph k V) (s : Fin k) (A : Finset V)
    (y : OtherPositions s → V) : Finset V :=
  A.filter fun v => completeTuple s y v ∈ G.toPalette.tuples

/-- The actual ordered-edge count in a vertex/complement rectangle. -/
def splitEdgeCount (G : KGraph k V) (s : Fin k) (A : Finset V)
    (B : Finset (OtherPositions s → V)) : ℕ :=
  ((cylinder s B A).filter fun x => x ∈ G.toPalette.tuples).card

theorem splitEdgeCount_eq_sum (G : KGraph k V) (s : Fin k) (A : Finset V)
    (B : Finset (OtherPositions s → V)) :
    splitEdgeCount G s A B = ∑ y ∈ B, (splitLink G s A y).card := by
  classical
  unfold splitEdgeCount cylinder
  rw [Finset.filter_image, Finset.card_image_of_injective _ (completeTuple_injective s)]
  simp only [Finset.card_filter, Finset.sum_product]
  rw [Finset.sum_comm]
  simp only [splitLink, Finset.card_filter]

theorem splitEdgeCount_real_eq_sum (G : KGraph k V) (s : Fin k) (A : Finset V)
    (B : Finset (OtherPositions s → V)) :
    (splitEdgeCount G s A B : ℝ) = ∑ y ∈ B, ((splitLink G s A y).card : ℝ) := by
  rw [splitEdgeCount_eq_sum, Nat.cast_sum]

theorem testDense_splitCoordinate_iff (G : KGraph k V) (s : Fin k) (d η : ℝ) :
    G.TestDense (splitCoordinate s) d η ↔
      ∀ (A : Finset V) (B : Finset (OtherPositions s → V)),
        d * A.card * B.card - η * (Fintype.card V : ℝ) ^ k ≤ splitEdgeCount G s A B := by
  constructor
  · intro h A B
    have h' := h (splitRelations s A B)
    simpa only [TestSystem.edgeCount, domain_splitRelations, card_cylinder,
      Nat.cast_mul, ← mul_assoc, splitEdgeCount] using h'
  · intro h Q
    simpa only [TestSystem.edgeCount, domain_splitCoordinate, card_cylinder,
      Nat.cast_mul, ← mul_assoc, splitEdgeCount] using
      h (splitVertexDomain Q) (splitOtherDomain Q)

/-- Sum of the positive link shortfalls, over every complementary tuple. -/
def splitDefect (G : KGraph k V) (s : Fin k) (A : Finset V) (d : ℝ) : ℝ :=
  ∑ y : OtherPositions s → V, max 0 (d * A.card - (splitLink G s A y).card)

theorem splitDefect_nonneg (G : KGraph k V) (s : Fin k) (A : Finset V) (d : ℝ) :
    0 ≤ splitDefect G s A d := Finset.sum_nonneg (fun _ _ => le_max_left _ _)

/-- Every rectangle shortfall is bounded by the single link-deficit sum. -/
theorem split_rectangle_shortfall_le_defect (G : KGraph k V) (s : Fin k)
    (A : Finset V) (B : Finset (OtherPositions s → V)) (d : ℝ) :
    d * A.card * B.card - splitEdgeCount G s A B ≤ splitDefect G s A d := by
  rw [splitEdgeCount_real_eq_sum]
  have he : d * A.card * B.card - ∑ y ∈ B, ((splitLink G s A y).card : ℝ) =
      ∑ y ∈ B, (d * A.card - (splitLink G s A y).card) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [he]
  calc
    _ ≤ ∑ y ∈ B, max 0 (d * A.card - (splitLink G s A y).card) :=
      Finset.sum_le_sum (fun _ _ => le_max_right _ _)
    _ ≤ splitDefect G s A d := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ B) (fun _ _ _ => le_max_left _ _)

theorem splitDefect_eq_shortfall (G : KGraph k V) (s : Fin k) (A : Finset V) (d : ℝ) :
    splitDefect G s A d =
      d * A.card * (Finset.univ.filter
        (fun y => (splitLink G s A y).card < d * A.card)).card -
      splitEdgeCount G s A (Finset.univ.filter
        (fun y => (splitLink G s A y).card < d * A.card)) := by
  classical
  rw [splitEdgeCount_real_eq_sum]
  have he (y : OtherPositions s → V) :
      max 0 (d * A.card - (splitLink G s A y).card) =
        if (splitLink G s A y).card < d * A.card then
          d * A.card - (splitLink G s A y).card else 0 := by
    split_ifs with h
    · exact max_eq_right (sub_nonneg.mpr h.le)
    · exact max_eq_left (sub_nonpos.mpr (le_of_not_gt h))
  simp only [splitDefect, he, ← Finset.sum_filter, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- Vertex/complement tests are equivalent to one deficit bound for each
vertex set, with the original ambient normalization unchanged. -/
theorem testDense_splitCoordinate_iff_defect (G : KGraph k V) (s : Fin k) (d η : ℝ) :
    G.TestDense (splitCoordinate s) d η ↔
      ∀ A : Finset V, splitDefect G s A d ≤ η * (Fintype.card V : ℝ) ^ k := by
  rw [testDense_splitCoordinate_iff]
  constructor
  · intro h A
    rw [splitDefect_eq_shortfall]
    have h' := h A (Finset.univ.filter
      (fun y => (splitLink G s A y).card < d * A.card))
    linarith only [h']
  · intro h A B
    have h' := (split_rectangle_shortfall_le_defect G s A B d).trans (h A)
    linarith only [h']

end SingletonTransfer.KGraph

namespace SingletonTransfer.VertexPairDensity

universe u v
variable {ι : Type u} {C : ι → Type v}

/-- One vertex against an arbitrary ordered pair. -/
def tests : TestSystem 3 := TestSystem.splitCoordinate 0

abbrev realizable (F : ∀ i, KGraph 3 (C i)) (d : ℝ) : Prop :=
  TestDensity.realizable F tests d

abbrev admissible (F : ∀ i, KGraph 3 (C i)) (d : ℝ) : Prop :=
  TestDensity.admissible F tests d

noncomputable def density (F : ∀ i, KGraph 3 (C i)) : ℝ :=
  TestDensity.density F tests

theorem density_nonneg {F : ∀ i, KGraph 3 (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) : 0 ≤ density F :=
  TestDensity.density_nonneg hF _

theorem density_le_one {F : ∀ i, KGraph 3 (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) : density F ≤ 1 :=
  TestDensity.density_le_one hF _

theorem le_density {F : ∀ i, KGraph 3 (C i)} {d : ℝ}
    (hd : admissible F d) : d ≤ density F := TestDensity.le_density hd

theorem realizable_of_lt_density {F : ∀ i, KGraph 3 (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd : d < density F) :
    realizable F d := TestDensity.realizable_of_lt_density hF hd

theorem le_density_of_realizable_lt {F : ∀ i, KGraph 3 (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {a : ℝ} (ha : a ≤ 1)
    (h : ∀ d < a, realizable F d) : a ≤ density F :=
  TestDensity.le_density_of_realizable_lt hF ha h

end SingletonTransfer.VertexPairDensity
