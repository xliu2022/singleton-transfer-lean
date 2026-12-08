module

public import SingletonTransfer.Structure.SparseSeedSums
public import Mathlib.Tactic

/-!
# Equally sized regular missing graphs with different pair invariants

The missing graph is the disjoint union of `7*i` complete four-vertex triple
systems and `4*(L-i)` Fano planes.  It has `28*L` vertices, every degree is
three, and its squared ordered pair-codegree sum is `168*L + 168*i`.
All finite components and their counts are explicit.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.NearCompleteSeeds

open KGraph
open scoped BigOperators

def tetrahedron : KGraph 3 (Fin 4) where
  edges := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}
  uniform := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

def fano : KGraph 3 (Fin 7) where
  edges := {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5},
    {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}
  uniform := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem tetrahedron_vertexDegree : ∀ x, tetrahedron.vertexDegree x = 3 := by decide

theorem fano_vertexDegree : ∀ x, fano.vertexDegree x = 3 := by decide

theorem tetrahedron_pairSquareSum : tetrahedron.pairSquareSum = 48 := by decide

theorem fano_pairSquareSum : fano.pairSquareSum = 42 := by decide

abbrev RawVertex (L i : ℕ) :=
  (Fin (7 * i) × Fin 4) ⊕ (Fin (4 * (L - i)) × Fin 7)

def rawMissing (L i : ℕ) : KGraph 3 (RawVertex L i) :=
  (cloneConstraints (V := Fin (7 * i)) tetrahedron).disjointSum
    (cloneConstraints (V := Fin (4 * (L - i))) fano)

theorem card_rawVertex (L i : ℕ) (hi : i ≤ L) :
    Fintype.card (RawVertex L i) = 28 * L := by
  simp only [RawVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem rawMissing_vertexDegree (L i : ℕ) (x : RawVertex L i) :
    (rawMissing L i).vertexDegree x = 3 := by
  cases x with
  | inl x =>
    exact (vertexDegree_disjointSum_left _ _ x).trans
      ((vertexDegree_cloneConstraints tetrahedron x.1 x.2).trans (tetrahedron_vertexDegree x.2))
  | inr x =>
    exact (vertexDegree_disjointSum_right _ _ x).trans
      ((vertexDegree_cloneConstraints fano x.1 x.2).trans (fano_vertexDegree x.2))

theorem rawMissing_pairSquareSum (L i : ℕ) (hi : i ≤ L) :
    (rawMissing L i).pairSquareSum = 168 * L + 168 * i := by
  rw [rawMissing, pairSquareSum_disjointSum, pairSquareSum_cloneConstraints,
    pairSquareSum_cloneConstraints, tetrahedron_pairSquareSum, fano_pairSquareSum]
  simp only [Fintype.card_fin]
  omega

def vertexEquiv (L i : ℕ) (hi : i ≤ L) : RawVertex L i ≃ Fin (28 * L) :=
  Fintype.equivFinOfCardEq (card_rawVertex L i hi)

/-- The missing graph on the same canonical vertex type for every `i`. -/
def missing (L i : ℕ) (hi : i ≤ L) : KGraph 3 (Fin (28 * L)) :=
  (rawMissing L i).relabel (vertexEquiv L i hi)

theorem missing_vertexDegree (L i : ℕ) (hi : i ≤ L) (x : Fin (28 * L)) :
    (missing L i hi).vertexDegree x = 3 := by
  obtain ⟨y, rfl⟩ := (vertexEquiv L i hi).surjective x
  exact (vertexDegree_relabel_three _ _ _).trans (rawMissing_vertexDegree L i y)

theorem missing_edges_card (L i : ℕ) (hi : i ≤ L) :
    (missing L i hi).edges.card = 28 * L := by
  simpa only [Fintype.card_fin] using
    edges_card_of_vertexDegree_three (missing L i hi) (missing_vertexDegree L i hi)

theorem missing_pairSquareSum (L i : ℕ) (hi : i ≤ L) :
    (missing L i hi).pairSquareSum = 168 * L + 168 * i := by
  rw [missing, pairSquareSum_relabel, rawMissing_pairSquareSum L i hi]

/-- A genuine vertex relabeling of two missing graphs forces the same index. -/
theorem eq_of_missing_relabel (L i j : ℕ) (hi : i ≤ L) (hj : j ≤ L)
    (e : Equiv.Perm (Fin (28 * L)))
    (he : (missing L i hi).relabel e = missing L j hj) : i = j := by
  have h := congrArg KGraph.pairSquareSum he
  rw [pairSquareSum_relabel, missing_pairSquareSum, missing_pairSquareSum] at h
  omega

end SingletonTransfer.Structure.NearCompleteSeeds
