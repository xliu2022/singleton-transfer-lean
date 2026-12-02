module

public import SingletonTransfer.Constructions.CSPLocalSatisfiability
public import SingletonTransfer.Weighted.BoxMean

/-! One common assignment for finite constraints of every bounded arity. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open scoped BigOperators

universe u v

/-- One actual constraint relation at each arity up to the fixed bound. -/
abbrev MixedSystem (h : ℕ) (V : Type u) (L : Type v) :=
  ∀ r : Fin (h+1), System r.val V L

namespace MixedSystem

variable {h : ℕ} {V : Type u} {L : Type v}

/-- The same actual labelling satisfies every arity. -/
def Satisfies (C : MixedSystem h V L) (σ : V → L) : Prop :=
  ∀ r, (C r).Satisfies σ

/-- One common labelling satisfies all induced constraints on the given set. -/
def SatisfiableOn (C : MixedSystem h V L) (S : Finset V) : Prop :=
  ∃ σ : V → L, ∀ r, ∀ ℓ x, x ∈ (C r).relations ℓ → (∀ i, x i ∈ S) →
    ∃ i, σ (x i) ≠ ℓ i

/-- Every small induced set admits a common satisfying assignment. -/
def LocallySatisfiable (C : MixedSystem h V L) (M : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ M → C.SatisfiableOn S

variable [Fintype V] [Fintype L]

/-- Sum of the actual normalized violated-clause counts over all arities. -/
def violationDensity (C : MixedSystem h V L) (σ : V → L) : ℝ :=
  ∑ r, ((C r).violationCount σ : ℝ) / (Fintype.card V : ℝ)^r.val

omit [Fintype L] in
theorem LocallySatisfiable.satisfies {C : MixedSystem h V L} {M : ℕ}
    (hC : C.LocallySatisfiable M) (hV : Fintype.card V ≤ M) :
    ∃ σ : V → L, C.Satisfies σ := by
  obtain ⟨σ,hσ⟩ := hC Finset.univ (by simpa only [Finset.card_univ] using hV)
  exact ⟨σ, fun r ℓ x hx => hσ r ℓ x hx (fun _ => Finset.mem_univ _)⟩

end MixedSystem
end SingletonTransfer.FiniteCSP
