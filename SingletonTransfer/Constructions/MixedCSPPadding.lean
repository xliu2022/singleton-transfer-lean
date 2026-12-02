module

public import SingletonTransfer.Constructions.MixedCSP
public import Mathlib.Data.Fin.Embedding

/-! Pad all bounded arities to one actual injective maximum-arity constraint system. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP.MixedSystem

open Finset

universe u v
attribute [local instance] Classical.propDecidable
variable {h : ℕ} {V : Type u} {L : Type v}

def paddingPositions (r : Fin (h+1)) : Fin r.val ↪ Fin h :=
  Fin.castLEEmb (Nat.le_of_lt_succ r.isLt)

variable [Fintype V]

def padded (C : MixedSystem h V L) : System h V L where
  relations ℓ := univ.filter fun x => Function.Injective x ∧
    ∃ r, (x ∘ paddingPositions r) ∈ (C r).relations (ℓ ∘ paddingPositions r)
  injective := fun _ _ hx => (mem_filter.mp hx).2.1

@[simp] theorem mem_padded (C : MixedSystem h V L) (ℓ : Fin h → L) (x : Fin h → V) :
    x ∈ C.padded.relations ℓ ↔ Function.Injective x ∧
      ∃ r, (x ∘ paddingPositions r) ∈ (C r).relations (ℓ ∘ paddingPositions r) := by
  simp only [padded,mem_filter,mem_univ,true_and]

theorem SatisfiableOn.padded {C : MixedSystem h V L} {S : Finset V}
    (hC : C.SatisfiableOn S) : C.padded.SatisfiableOn S := by
  obtain ⟨σ,hσ⟩ := hC
  refine ⟨σ,?_⟩
  intro ℓ x hx hS
  obtain ⟨_,r,hr⟩ := (mem_padded C ℓ x).mp hx
  obtain ⟨i,hi⟩ := hσ r (ℓ ∘ paddingPositions r) (x ∘ paddingPositions r) hr
    (fun i => hS (paddingPositions r i))
  exact ⟨paddingPositions r i,hi⟩

theorem LocallySatisfiable.padded {C : MixedSystem h V L} {M : ℕ}
    (hC : C.LocallySatisfiable M) : C.padded.LocallySatisfiable M :=
  fun S hS => (hC S hS).padded

end SingletonTransfer.FiniteCSP.MixedSystem
