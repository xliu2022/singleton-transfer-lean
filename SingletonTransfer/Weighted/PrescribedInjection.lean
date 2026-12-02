module

public import SingletonTransfer.Weighted.UniformInjectionExtension
public import SingletonTransfer.Weighted.InjectionChannelContraction

/-! Uniform completions of arbitrarily prescribed distinct positions and values. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.PrescribedInjection

open Finset

universe u v
attribute [local instance] Classical.propDecidable
variable {P : Type u} {X : Type v} [Fintype P] [Fintype X]
  [DecidableEq P] [DecidableEq X]

abbrev FreePos (S : Finset P) := {p : P // p ∉ S}
abbrev FreeVal {S : Finset P} (a : S ↪ X) := {x : X // x ∉ Set.range (a : S → X)}
abbrev Completions {S : Finset P} (a : S ↪ X) := {e : P ↪ X // ∀ p : S, e p.val = a p}

instance (S : Finset P) : Fintype (FreePos S) := inferInstanceAs (Fintype {p : P // p ∉ S})
instance {S : Finset P} (a : S ↪ X) : Fintype (FreeVal a) :=
  inferInstanceAs (Fintype {x : X // x ∉ Set.range (a : S → X)})
instance {S : Finset P} (a : S ↪ X) : Fintype (Completions a) :=
  inferInstanceAs (Fintype {e : P ↪ X // ∀ p : S, e p.val = a p})

variable {S : Finset P} (a : S ↪ X)

def assemble (e : FreePos S ↪ FreeVal a) : P ↪ X where
  toFun p := if hp : p ∈ S then a ⟨p,hp⟩ else (e ⟨p,hp⟩).val
  inj' := by
    intro p q hpq
    dsimp only at hpq
    split_ifs at hpq with hp hq hq
    · exact congrArg Subtype.val (a.injective hpq)
    · exact ((e ⟨q,hq⟩).property ⟨⟨p,hp⟩,hpq⟩).elim
    · exact ((e ⟨p,hp⟩).property ⟨⟨q,hq⟩,hpq.symm⟩).elim
    · exact congrArg Subtype.val (e.injective (Subtype.ext hpq))

omit [Fintype P] [Fintype X] [DecidableEq X] in
@[simp] theorem assemble_fixed (e : FreePos S ↪ FreeVal a) (p : S) :
    assemble a e p.val = a p := by
  change (if hp : p.val ∈ S then a ⟨p.val,hp⟩ else (e ⟨p.val,hp⟩).val) = a p
  simp only [p.property,dite_true]

omit [Fintype P] [Fintype X] [DecidableEq X] in
@[simp] theorem assemble_free (e : FreePos S ↪ FreeVal a) (p : FreePos S) :
    assemble a e p.val = (e p).val := by
  change (if hp : p.val ∈ S then a ⟨p.val,hp⟩ else (e ⟨p.val,hp⟩).val) = (e p).val
  simp only [p.property,dite_false]

def restrict (e : Completions a) : FreePos S ↪ FreeVal a where
  toFun p := ⟨e.val p.val,by
    rintro ⟨q,hq⟩
    have hpq : p.val = q.val := e.val.injective (hq.symm.trans (e.property q).symm)
    exact p.property (hpq ▸ q.property)⟩
  inj' := by
    intro p q hpq
    exact Subtype.ext (e.val.injective (congrArg Subtype.val hpq))

omit [Fintype P] [Fintype X] [DecidableEq P] [DecidableEq X] in
@[simp] theorem restrict_apply (e : Completions a) (p : FreePos S) :
    (restrict a e p).val = e.val p.val := rfl

def completionEquiv : Completions a ≃ (FreePos S ↪ FreeVal a) where
  toFun := restrict a
  invFun e := ⟨assemble a e,assemble_fixed a e⟩
  left_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro p
    by_cases hp : p ∈ S
    · exact (assemble_fixed a (restrict a e) ⟨p,hp⟩).trans (e.property ⟨p,hp⟩).symm
    · exact assemble_free a (restrict a e) ⟨p,hp⟩
  right_inv e := by
    apply Function.Embedding.ext
    intro p
    apply Subtype.ext
    exact assemble_free a e p

@[simp] theorem card_freePos (S : Finset P) : Fintype.card (FreePos S) = Fintype.card P-S.card := by
  let e : FreePos S ≃ (univ \ S : Finset P) :=
    Equiv.subtypeEquivRight (fun p => by simp)
  rw [Fintype.card_congr e,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ]

omit [Fintype P] [DecidableEq P] in
@[simp] theorem card_freeVal : Fintype.card (FreeVal a) = Fintype.card X-S.card := by
  calc
    _ = Fintype.card (InjectionChannel.remaining a) :=
      Fintype.card_congr (InjectionChannel.remainingEquiv a)
    _ = _ := by simp only [Fintype.card_coe,InjectionChannel.card_remaining]

theorem card_completions : Fintype.card (Completions a) =
    (Fintype.card X-S.card).descFactorial (Fintype.card P-S.card) := by
  rw [Fintype.card_congr (completionEquiv a),Fintype.card_embedding_eq,card_freePos,card_freeVal]

theorem nonempty_completions (hPX : Fintype.card P ≤ Fintype.card X) :
    Nonempty (Completions a) := by
  have h : Fintype.card (FreePos S) ≤ Fintype.card (FreeVal a) := by
    rw [card_freePos,card_freeVal]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨(completionEquiv a).symm e⟩

end SingletonTransfer.PrescribedInjection
