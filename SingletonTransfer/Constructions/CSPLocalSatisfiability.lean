module

public import SingletonTransfer.Constructions.FiniteCSP

/-!
# Actual local satisfiability and embeddings

A local satisfying assignment is an ordinary labelling of the ambient
vertices, required to satisfy all clauses whose variables lie in the
specified finite set. The labels outside that set impose no condition.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP.System

open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

variable {k : ℕ} {V : Type u} {L : Type v} {J : Type w}

/-- Actual satisfaction on one induced set of variables. -/
def SatisfiableOn (C : System k V L) (S : Finset V) : Prop :=
  ∃ σ : V → L, ∀ ℓ x, x ∈ C.relations ℓ → (∀ i, x i ∈ S) →
    ∃ i, σ (x i) ≠ ℓ i

/-- Every induced set with at most the prescribed number of variables has
an actual satisfying assignment. -/
def LocallySatisfiable (C : System k V L) (M : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ M → C.SatisfiableOn S

theorem LocallySatisfiable.mono {C : System k V L} {M N : ℕ}
    (h : C.LocallySatisfiable M) (hNM : N ≤ M) : C.LocallySatisfiable N :=
  fun S hS => h S (hS.trans hNM)

variable [Fintype V]

/-- Local satisfiability already settles hosts below the local cutoff. -/
theorem LocallySatisfiable.satisfiable {C : System k V L} {M : ℕ}
    (h : C.LocallySatisfiable M) (hV : Fintype.card V ≤ M) : C.Satisfiable := by
  obtain ⟨σ, hσ⟩ := h Finset.univ (by simpa only [Finset.card_univ] using hV)
  exact ⟨σ, fun ℓ x hx => hσ ℓ x hx (fun _ => Finset.mem_univ _)⟩

variable [Fintype J]

omit [Fintype V] in
/-- A small actual constraint-preserving map pulls a local assignment back.
The conclusion does not need to assume that this map is injective. -/
theorem LocallySatisfiable.of_hom {C : System k V L} {D : System k J L} {M : ℕ}
    (h : C.LocallySatisfiable M) (hJ : Fintype.card J ≤ M)
    {f : J → V} (hf : D.Hom C f) : D.Satisfiable := by
  let S := Finset.univ.image f
  have hS : S.card ≤ M := (show S.card ≤ Fintype.card J by
    simpa only [S, Finset.card_univ] using (Finset.card_image_le (s := Finset.univ) (f := f))).trans hJ
  obtain ⟨σ, hσ⟩ := h S hS
  refine ⟨σ ∘ f, ?_⟩
  intro ℓ x hx
  exact hσ ℓ (fun i => f (x i)) (hf ℓ x hx)
    (fun i => Finset.mem_image.mpr ⟨x i, Finset.mem_univ _, rfl⟩)

end SingletonTransfer.FiniteCSP.System
