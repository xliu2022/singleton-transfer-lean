module

public import SingletonTransfer.Structure.JoinUnequalEditLimits

/-!
# Lemma 4.3: complete general-order edit comparison

The data adjustment is built into the statement.  A retained set has the
minimum of the two original data orders.  In particular the smaller data
hypergraph is retained completely, and the larger one is genuinely
restricted by deleting its excess vertices.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u v w z t

def minOrderVertices (D : Type u) [Fintype D] (n : ℕ) : Finset D :=
  Classical.choose (Finset.exists_subset_card_eq
    (show min (Fintype.card D) n ≤ (Finset.univ : Finset D).card by
      simpa only [Finset.card_univ] using min_le_left (Fintype.card D) n))

theorem card_minOrderVertices (D : Type u) [Fintype D] (n : ℕ) :
    (minOrderVertices D n).card = min (Fintype.card D) n :=
  (Classical.choose_spec (Finset.exists_subset_card_eq
    (show min (Fintype.card D) n ≤ (Finset.univ : Finset D).card by
      simpa only [Finset.card_univ] using min_le_left (Fintype.card D) n))).2

theorem minOrderVertices_eq_univ (D : Type u) [Fintype D] {n : ℕ}
    (hn : Fintype.card D ≤ n) : minOrderVertices D n = Finset.univ :=
  Finset.eq_univ_of_card _ (by rw [card_minOrderVertices, min_eq_left hn])

def minOrderDataEquiv (D : Type u) (E : Type v) [Fintype D] [Fintype E] :
    minOrderVertices E (Fintype.card D) ≃ minOrderVertices D (Fintype.card E) :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_coe, card_minOrderVertices, min_comm])

/-- Actual unlabelled edit distance after deleting the excess vertices
from the larger of the two data hypergraphs. -/
def adjustedDataEditDistance {k : ℕ} {D : Type u} {E : Type v}
    [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (B : KGraph k D) (C : KGraph k E) : ℝ :=
  editDistance (B.induce (minOrderVertices D (Fintype.card E)))
    ((C.induce (minOrderVertices E (Fintype.card D))).relabel (minOrderDataEquiv D E))

/-- Lemma 4.3 in the manuscript normalization.  The finite graphs, the
vertex deletions, both edit distances, and both vanishing error sequences
are actual objects.  Root classes can have arbitrary convergent orders. -/
theorem lemma_4_3
    {I : Type u} [Fintype I] [DecidableEq I]
    {r : ℕ} (hrank : 3 ≤ r) (hq : r ≤ Fintype.card I)
    {w b : ℝ} (hw : 0 < w) (hb : 0 < b)
    (D : ℕ → Type v) (E : ℕ → Type t)
    (R : ℕ → I → Type w) (T : ℕ → I → Type z)
    [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
    [∀ j i, Fintype (R j i)] [∀ j i, DecidableEq (R j i)]
    [∀ j i, Fintype (T j i)] [∀ j i, DecidableEq (T j i)]
    (e : ∀ j, JoinVertex (E j) (T j) ≃ JoinVertex (D j) (R j))
    (hN : Tendsto (fun j => Fintype.card (JoinVertex (D j) (R j))) atTop atTop)
    (hd : Tendsto (fun j => (Fintype.card (D j) : ℝ) /
      Fintype.card (JoinVertex (D j) (R j))) atTop (nhds b))
    (he : Tendsto (fun j => (Fintype.card (E j) : ℝ) /
      Fintype.card (JoinVertex (D j) (R j))) atTop (nhds b))
    (hr : ∀ i, Tendsto (fun j => (Fintype.card (R j i) : ℝ) /
      Fintype.card (JoinVertex (D j) (R j))) atTop (nhds w))
    (ht : ∀ i, Tendsto (fun j => (Fintype.card (T j i) : ℝ) /
      Fintype.card (JoinVertex (D j) (R j))) atTop (nhds w))
    (B : ∀ j, KGraph r (D j)) (C : ∀ j, KGraph r (E j)) :
    ∃ ε η : ℕ → ℝ,
      Tendsto ε atTop (nhds 0) ∧ Tendsto η atTop (nhds 0) ∧
      (∀ j, 0 ≤ ε j ∧ 0 ≤ η j) ∧ ∀ᶠ j in atTop,
        editDistance (canonicalJoin (B j) (R j))
            ((canonicalJoin (C j) (T j)).relabel (e j)) ≤
          b ^ r * adjustedDataEditDistance (B j) (C j) + ε j ∧
        adjustedDataEditDistance (B j) (C j) ≤
          (b⁻¹ ^ r + (r : ℝ) /
            (((Fintype.card I - 2).descFactorial (r - 2) : ℝ) * w ^ (r - 2) * w * b)) *
            editDistance (canonicalJoin (B j) (R j))
              ((canonicalJoin (C j) (T j)).relabel (e j)) + η j := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  simpa only [adjustedDataEditDistance, limitingJoinEditCoefficient, Nat.add_sub_cancel] using
    exists_unequal_canonicalJoin_edit_errors (by omega : 0 < m) hq hw hb D E R T e
      hN hd he hr ht B C
      (fun j => minOrderVertices (D j) (Fintype.card (E j)))
      (fun j => minOrderVertices (E j) (Fintype.card (D j)))
      (fun j => card_minOrderVertices (D j) (Fintype.card (E j)))
      (fun j => by rw [card_minOrderVertices, min_comm])
      (fun j => minOrderDataEquiv (D j) (E j))

end SingletonTransfer.KGraph
