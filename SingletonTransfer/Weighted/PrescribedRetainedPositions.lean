module

public import SingletonTransfer.Weighted.PrescribedHeadTail

/-! # Explicit retained lists, including all their deterministic pinned entries -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PrescribedInjection

open Finset WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {P : Type u} {X : Type v} [Fintype P] [Fintype X]
  [DecidableEq P] [DecidableEq X] {S : Finset P}

abbrev RetainedPos (S R : Finset P) := {p : P // p ∈ R ∧ p ∉ S}

def retainedCount (S R : Finset P) : ℕ := Fintype.card (RetainedPos S R)

def retainedEmbedding (S R : Finset P) : Fin (retainedCount S R) ↪ FreePos S where
  toFun j := ⟨((Fintype.equivFin (RetainedPos S R)).symm j).val,
    ((Fintype.equivFin (RetainedPos S R)).symm j).property.2⟩
  inj' := by
    intro i j hij
    apply (Fintype.equivFin (RetainedPos S R)).symm.injective
    exact Subtype.ext (congrArg (fun z : FreePos S => z.val) hij)

def retained (a : S ↪ X) (R : Finset P) (e : Completions a) :
    Fin (retainedCount S R) ↪ FreeVal a :=
  (retainedEmbedding S R).trans (restrict a e)

def readRetained (a : S ↪ X) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) (p : R) : X :=
  if hp : p.val ∈ S then a ⟨p.val, hp⟩
  else (b (Fintype.equivFin (RetainedPos S R) ⟨p.val, p.property, hp⟩)).val

omit [Fintype X] [DecidableEq X] in
theorem readRetained_retained (a : S ↪ X) (R : Finset P) (e : Completions a) (p : R) :
    readRetained a R (retained a R e) p = e.val p.val := by
  unfold readRetained
  split_ifs with hp
  · exact (e.property ⟨p.val, hp⟩).symm
  · change (e.val ((Fintype.equivFin (RetainedPos S R)).symm
      (Fintype.equivFin (RetainedPos S R) ⟨p.val, p.property, hp⟩)).val) = e.val p.val
    rw [Equiv.symm_apply_apply]

omit [Fintype X] [DecidableEq X] in
theorem retainedEmbedding_ne {p : FreePos S} (R : Finset P) (hp : p.val ∉ R)
    (j : Fin (retainedCount S R)) : retainedEmbedding S R j ≠ p := by
  intro h
  have he : ((Fintype.equivFin (RetainedPos S R)).symm j).val = p.val := congrArg Subtype.val h
  exact hp (he ▸ ((Fintype.equivFin (RetainedPos S R)).symm j).property.1)

omit [Fintype X] [DecidableEq X] in
theorem retainedCount_le_card (R : Finset P) : retainedCount S R ≤ Fintype.card P := by
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem retained_room (a : S ↪ X) (hPX : Fintype.card P ≤ Fintype.card X)
    (R : Finset P) : retainedCount S R ≤ Fintype.card (FreeVal a) := by
  have h := (Fintype.card_le_of_embedding (retainedEmbedding S R)).trans (free_card_le a hPX)
  simpa only [Fintype.card_fin] using h

theorem retained_head_room (a : S ↪ X) (hPX : Fintype.card P ≤ Fintype.card X)
    (p : FreePos S) (R : Finset P) (hp : p.val ∉ R) :
    retainedCount S R < Fintype.card (FreeVal a) := by
  have h := (Fintype.card_le_of_embedding
    (consFreeEmbedding p (retainedEmbedding S R) (retainedEmbedding_ne R hp))).trans
      (free_card_le a hPX)
  rw [Fintype.card_fin] at h
  omega

theorem mean_retained (a : S ↪ X) (hPX : Fintype.card P ≤ Fintype.card X)
    (R : Finset P) (g : (Fin (retainedCount S R) ↪ FreeVal a) → ℝ) :
    mean (uniformWeight (Completions a)) (fun e => g (retained a R e)) =
      mean (uniformWeight (Fin (retainedCount S R) ↪ FreeVal a)) g :=
  mean_restrict_free a hPX (retainedEmbedding S R) g

end SingletonTransfer.PrescribedInjection
