module

public import SingletonTransfer.Constructions.TypedPatternRows

/-! # Distinct actual typed-pattern copies meet in at most one vertex -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TypedPattern

open Finset FiniteCSP LinearBoxHitter

universe u v

variable {Q : Type u} {P : Type v} [Fintype Q] [DecidableEq Q] [Fintype P]
  {H q : ℕ}

def occurrenceSupport (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (p : P) (s : SlotAssignment (type p) H q) (r : Row Q P H q) : Finset (Vertex Q P H q) :=
  System.support (occurrenceVertex b type p s r)

theorem occurrence_intersection_card_le (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (p p' : P) (s : SlotAssignment (type p) H q)
    (s' : SlotAssignment (type p') H q) (r r' : Row Q P H q) :
    ((occurrenceSupport b type p s r) ∩ (occurrenceSupport b type p' s' r')).card ≤
      (agreement r r').card := by
  have hmap : ((occurrenceSupport b type p s r) ∩ (occurrenceSupport b type p' s' r')).card ≤
      ((System.support (rowClause (encodedTuple b type hb p s) r)) ∩
        (System.support (rowClause (encodedTuple b type hb p' s') r'))).card := by
    apply card_le_card_of_injOn vertexEmbedding
    · intro v hv
      obtain ⟨hv, hv'⟩ := mem_inter.mp hv
      obtain ⟨i, hi⟩ := (System.mem_support _ _).mp hv
      obtain ⟨j, hj⟩ := (System.mem_support _ _).mp hv'
      apply mem_inter.mpr
      constructor
      · rw [← hi, vertexEmbedding_occurrence b type hb]
        exact (System.mem_support _ _).mpr ⟨_, rfl⟩
      · rw [← hj, vertexEmbedding_occurrence b type hb]
        exact (System.mem_support _ _).mpr ⟨_, rfl⟩
    · intro v _ w _ h
      exact vertexEmbedding.injective h
  exact hmap.trans (rowClause_intersection_card_le
    (encodedTuple b type hb p s) (encodedTuple b type hb p' s') r r')

def support (hq : 0 < q) (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (e : Occurrence hq b type hb) : Finset (Vertex Q P H q) :=
  occurrenceSupport b type e.1 e.2.1 e.2.2.val

theorem supports_linear (hq : 0 < q) (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (e f : Occurrence hq b type hb) (hef : e ≠ f) :
    ((support hq b type hb e) ∩ (support hq b type hb f)).card ≤ 1 := by
  have hr : e.2.2.val ∈ liftRows (H + 1) (baseOrder Q P H q) q :=
    ((mem_rowsForClause (code hq b type hb e.1 e.2.1) e.2.2.val).mp e.2.2.property).1
  have hr' : f.2.2.val ∈ liftRows (H + 1) (baseOrder Q P H q) q :=
    ((mem_rowsForClause (code hq b type hb f.1 f.2.1) f.2.2.val).mp f.2.2.property).1
  have hne : e.2.2.val ≠ f.2.2.val := fun h => hef (occurrence_row_injective hq b type hb h)
  exact (occurrence_intersection_card_le b type hb e.1 f.1 e.2.1 f.2.1 e.2.2.val f.2.2.val).trans
    ((liftRows_spec (H + 1) (baseOrder Q P H q) q).1 e.2.2.val hr f.2.2.val hr' hne)

end SingletonTransfer.TypedPattern
