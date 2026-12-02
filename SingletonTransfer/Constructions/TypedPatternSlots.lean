module

public import SingletonTransfer.Constructions.CSPMatchingRows
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Finite slots for typed patterns with repeated types

Every type receives `q*H` slots. One majority label contains at least `H`
slots, enough to realize all occurrences of that type in any pattern of
order at most `H` by distinct actual base vertices.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TypedPattern

open Finset FiniteCSP

universe u v

variable {Q : Type u} {P : Type v} {H q : ℕ}

abbrev Base (Q : Type u) (P : Type v) (H q : ℕ) :=
  (Q × Fin (q * H)) ⊕ (P × Fin (H + 1))

abbrev SlotAssignment {b : ℕ} (type : Fin b → Q) (H q : ℕ) :=
  {s : Fin b → Fin (q * H) // Function.Injective (fun i => (type i, s i))}

def paddedTuple (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (_hb : ∀ p, b p ≤ H) (p : P) (s : SlotAssignment (type p) H q) :
    Fin (H + 1) → Base Q P H q := fun i =>
  if hi : i.val < b p then Sum.inl (type p ⟨i.val, hi⟩, s.val ⟨i.val, hi⟩)
  else Sum.inr (p, i)

theorem paddedTuple_last (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (p : P) (s : SlotAssignment (type p) H q) :
    paddedTuple b type hb p s (Fin.last H) = Sum.inr (p, Fin.last H) := by
  simp only [paddedTuple, Fin.val_last]
  exact dite_eq_right (Nat.not_lt.mpr (hb p))

theorem paddedTuple_castLE (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (p : P) (s : SlotAssignment (type p) H q) (i : Fin (b p)) :
    paddedTuple b type hb p s (Fin.castLE ((hb p).trans (Nat.le_succ H)) i) =
      Sum.inl (type p i, s.val i) := by
  simp only [paddedTuple, Fin.val_castLE, dite_eq_left i.isLt]

theorem paddedTuple_injective (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (p : P) (s : SlotAssignment (type p) H q) :
    Function.Injective (paddedTuple b type hb p s) := by
  intro i j hij
  by_cases hi : i.val < b p
  · by_cases hj : j.val < b p
    · simp only [paddedTuple, dite_eq_left hi, dite_eq_left hj] at hij
      have he := s.property (Sum.inl.inj hij)
      exact Fin.ext (congrArg (fun z : Fin (b p) => z.val) he)
    · simp [paddedTuple, hi, hj] at hij
  · by_cases hj : j.val < b p
    · simp [paddedTuple, hi, hj] at hij
    · simp only [paddedTuple, dite_eq_right hi, dite_eq_right hj] at hij
      exact congrArg Prod.snd (Sum.inr.inj hij)

theorem paddedTuple_code_injective (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) :
    Function.Injective (fun z : Σ p : P, SlotAssignment (type p) H q =>
      paddedTuple b type hb z.1 z.2) := by
  intro z w h
  obtain ⟨p, s⟩ := z
  obtain ⟨p', s'⟩ := w
  change paddedTuple b type hb p s = paddedTuple b type hb p' s' at h
  have hp : p = p' := by
    have he := congrFun h (Fin.last H)
    rw [paddedTuple_last, paddedTuple_last] at he
    exact congrArg Prod.fst (Sum.inr.inj he)
  subst p'
  have hs : s = s' := by
    apply Subtype.ext
    funext i
    have he := congrFun h (Fin.castLE ((hb p).trans (Nat.le_succ H)) i)
    rw [paddedTuple_castLE, paddedTuple_castLE] at he
    exact congrArg Prod.snd (Sum.inl.inj he)
  subst s'
  rfl

/-- A single label per type can be realized by an injective slot assignment
for every bounded typed pattern, including repeated type occurrences. -/
theorem exists_majority_slots (hq : 0 < q) (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (σ : Base Q P H q → Fin q) :
    ∃ τ : Q → Fin q, ∀ p : P, ∃ s : SlotAssignment (type p) H q,
      ∀ i : Fin (b p), σ (Sum.inl (type p i, s.val i)) = τ (type p i) := by
  classical
  choose τ hτ using (fun a : Q => exists_majority_label hq
    (fun j : Fin (q * H) => σ (Sum.inl (a, j))))
  let S : Q → Finset (Fin (q * H)) := fun a => univ.filter (fun j => σ (Sum.inl (a, j)) = τ a)
  have hcard (a : Q) : H ≤ Fintype.card (S a) := by
    rw [Fintype.card_coe]
    exact Nat.le_of_mul_le_mul_left (hτ a) hq
  have hemb (a : Q) : Nonempty (Fin H ↪ S a) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard a)
  let e (a : Q) : Fin H ↪ S a := Classical.choice (hemb a)
  refine ⟨τ, ?_⟩
  intro p
  let s : Fin (b p) → Fin (q * H) := fun i => (e (type p i) (Fin.castLE (hb p) i)).val
  have hinj : Function.Injective (fun i => (type p i, s i)) := by
    intro i j hij
    have ht : type p i = type p j := congrArg Prod.fst hij
    have hs : s i = s j := congrArg Prod.snd hij
    dsimp [s] at hs
    rw [ht] at hs
    have hsub := Subtype.ext hs
    have hfin := (e (type p j)).injective hsub
    exact Fin.ext (congrArg (fun z : Fin H => z.val) hfin)
  refine ⟨⟨s, hinj⟩, ?_⟩
  intro i
  exact (mem_filter.mp (e (type p i) (Fin.castLE (hb p) i)).property).2

end SingletonTransfer.TypedPattern
