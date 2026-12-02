module

public import SingletonTransfer.Regularity.PrescribedLabels
public import Mathlib.Data.Fintype.BigOperators

/-!
# Equal-size chunks of actual finite cells

Each old finite cell is divided into full chunks of the prescribed size and a
remainder whose size is exactly the division remainder. The construction also
works for empty old cells and cells smaller than one full chunk.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

/-- Full chunks of a finite set, together with its leftover points. -/
structure EqualSizeChunks {X : Type u} [DecidableEq X] (S : Finset X) (h : ℕ) where
  chunk : Fin (S.card / h) → Finset X
  remainder : Finset X
  chunk_subset : ∀ i, chunk i ⊆ S
  remainder_subset : remainder ⊆ S
  chunk_card : ∀ i, (chunk i).card = h
  remainder_card : remainder.card = S.card % h
  disjoint : ∀ i j, i ≠ j → Disjoint (chunk i) (chunk j)
  disjoint_remainder : ∀ i, Disjoint (chunk i) remainder
  cover : (Finset.univ.biUnion chunk) ∪ remainder = S

/-- Quotient-and-remainder arithmetic is realized by disjoint actual subsets. -/
theorem nonempty_equalSizeChunks {X : Type u} [DecidableEq X] (S : Finset X) (h : ℕ) :
    Nonempty (EqualSizeChunks S h) := by
  let n : Option (Fin (S.card / h)) → ℕ
    | none => S.card % h
    | some _ => h
  have hn : ∑ i, n i = S.card := by
    simp only [Fintype.sum_option, n, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    simpa only [Nat.mul_comm] using Nat.mod_add_div S.card h
  obtain ⟨A, hA, hAcard, hAdisj, hAcover⟩ := exists_partition_card S n hn
  refine ⟨{
    chunk := fun i => A (some i)
    remainder := A none
    chunk_subset := fun i => hA (some i)
    remainder_subset := hA none
    chunk_card := fun i => hAcard (some i)
    remainder_card := hAcard none
    disjoint := fun i j hij => hAdisj (some i) (some j) (by simpa using hij)
    disjoint_remainder := fun i => hAdisj (some i) none (by simp)
    cover := ?_ }⟩
  refine Eq.trans ?_ hAcover
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, hi⟩ | hx)
    · exact ⟨some i, hi⟩
    · exact ⟨none, hx⟩
  · rintro ⟨i, hi⟩
    cases i with
    | none => exact Or.inr hi
    | some j => exact Or.inl ⟨j, hi⟩

theorem EqualSizeChunks.remainder_card_lt {X : Type u} [DecidableEq X]
    {S : Finset X} {h : ℕ} (P : EqualSizeChunks S h) (hh : 0 < h) :
    P.remainder.card < h := by
  rw [P.remainder_card]
  exact Nat.mod_lt _ hh

theorem EqualSizeChunks.remainder_card_le {X : Type u} [DecidableEq X]
    {S : Finset X} {h : ℕ} (P : EqualSizeChunks S h) (hh : 0 < h) :
    P.remainder.card ≤ h - 1 := by
  have := P.remainder_card_lt hh
  omega

end SingletonTransfer.Regularity
