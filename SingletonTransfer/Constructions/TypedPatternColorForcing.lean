module

public import SingletonTransfer.Constructions.TypedPatternRows

/-! # Every coloring of the actual lift realizes all typed pattern colors -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TypedPattern

open Finset FiniteCSP

universe u v

variable {Q : Type u} {P : Type v} [Fintype Q] [Fintype P] {H q : ℕ}

def extendColor (hq : 0 < q) (σ : Vertex Q P H q → Fin q)
    (z : Fin (baseOrder Q P H q) × Fin (rowOrder Q P H q)) : Fin q :=
  match (baseEquiv : Base Q P H q ≃ Fin (baseOrder Q P H q)).symm z.1 with
  | Sum.inl (a, s) => σ (a, s, z.2)
  | Sum.inr _ => ⟨0, hq⟩

theorem extendColor_vertex (hq : 0 < q) (σ : Vertex Q P H q → Fin q) (z : Vertex Q P H q) :
    extendColor hq σ (vertexEmbedding z) = σ z := by
  change (match (baseEquiv : Base Q P H q ≃ Fin (baseOrder Q P H q)).symm
    (baseEquiv (Sum.inl (z.1, z.2.1))) with
    | Sum.inl (a, s) => σ (a, s, z.2.2)
    | Sum.inr _ => ⟨0, hq⟩) = σ z
  rw [Equiv.symm_apply_apply]

theorem exists_matching_pattern_rows (hq : 0 < q)
    (b : P → ℕ) (type : ∀ p, Fin (b p) → Q) (hb : ∀ p, b p ≤ H)
    (σ : Vertex Q P H q → Fin q) :
    ∃ τ : Q → Fin q, ∀ p : P,
      ∃ (s : SlotAssignment (type p) H q) (r : Row Q P H q),
        r ∈ rows hq b type hb p s ∧
          ∀ i : Fin (b p), σ (occurrenceVertex b type p s r i) = τ (type p i) := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := exists_matching_rows (k := H + 1) hq (extendColor hq σ)
  obtain ⟨τ, hτ⟩ := exists_majority_slots hq b type hb (fun v => σ₀ (baseEquiv v))
  refine ⟨τ, ?_⟩
  intro p
  obtain ⟨s, hs⟩ := hτ p
  obtain ⟨r, hr, htag, hrow⟩ := hσ₀ (code hq b type hb p s)
  refine ⟨s, r, (mem_rowsForClause _ _).mpr ⟨hr, htag⟩, ?_⟩
  intro i
  calc
    σ (occurrenceVertex b type p s r i) =
        extendColor hq σ (vertexEmbedding (occurrenceVertex b type p s r i)) :=
      (extendColor_vertex hq σ _).symm
    _ = σ₀ (baseEquiv (Sum.inl (type p i, s.val i))) :=
      hrow (baseEquiv (Sum.inl (type p i, s.val i)))
    _ = τ (type p i) := hs i

end SingletonTransfer.TypedPattern
