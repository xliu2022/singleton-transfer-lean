module

public import SingletonTransfer.Hypergraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite-domain constraint systems with actual forbidden assignments

A constraint forbids one label tuple on distinct ordered variables. The
same unordered support may carry several constraints, and every occurrence
is retained explicitly. Satisfaction is a genuine vertex labelling, and a
constraint-preserving map pulls every satisfying labelling back.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FiniteCSP

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

/-- Actual ordered constraints indexed by their forbidden label tuples. -/
structure System (k : ℕ) (V : Type u) (L : Type v) where
  relations : (Fin k → L) → Finset (Fin k → V)
  injective : ∀ ℓ x, x ∈ relations ℓ → Function.Injective x

namespace System

variable {k : ℕ} {V : Type u} {L : Type v} {W : Type w}

/-- No listed forbidden assignment is realised by the vertex labelling. -/
def Satisfies (C : System k V L) (σ : V → L) : Prop :=
  ∀ ℓ x, x ∈ C.relations ℓ → ∃ i, σ (x i) ≠ ℓ i

/-- Existence of an actual global satisfying labelling. -/
def Satisfiable (C : System k V L) : Prop := ∃ σ : V → L, C.Satisfies σ

/-- Preserve every actual ordered constraint and its forbidden assignment. -/
def Hom (C : System k V L) (D : System k W L) (f : V → W) : Prop :=
  ∀ ℓ x, x ∈ C.relations ℓ → (fun i => f (x i)) ∈ D.relations ℓ

theorem Satisfies.comp {C : System k V L} {D : System k W L}
    {f : V → W} (hf : C.Hom D f) {σ : W → L} (hσ : D.Satisfies σ) :
    C.Satisfies (σ ∘ f) := by
  intro ℓ x hx
  exact hσ ℓ (fun i => f (x i)) (hf ℓ x hx)

theorem Satisfiable.of_hom {C : System k V L} {D : System k W L}
    {f : V → W} (hf : C.Hom D f) (hD : D.Satisfiable) : C.Satisfiable := by
  obtain ⟨σ, hσ⟩ := hD
  exact ⟨σ ∘ f, hσ.comp hf⟩

/-- The actual variables of one ordered clause. -/
def support (x : Fin k → V) : Finset V := Finset.univ.image x

@[simp] theorem mem_support (x : Fin k → V) (v : V) :
    v ∈ support x ↔ ∃ i, x i = v := by simp only [support, Finset.mem_image,
      Finset.mem_univ, true_and]

/-- Distinct actual clauses share at most one variable. -/
def IsLinear (C : System k V L) : Prop :=
  ∀ ℓ x, x ∈ C.relations ℓ → ∀ ℓ' y, y ∈ C.relations ℓ' →
    (ℓ, x) ≠ (ℓ', y) → ((support x) ∩ support y).card ≤ 1

/-- Actual forbidden clauses realised by a specified vertex labelling. -/
def violated (C : System k V L) (σ : V → L) (ℓ : Fin k → L) : Finset (Fin k → V) :=
  (C.relations ℓ).filter fun x => ∀ i, σ (x i) = ℓ i

@[simp] theorem mem_violated (C : System k V L) (σ : V → L)
    (ℓ : Fin k → L) (x : Fin k → V) :
    x ∈ C.violated σ ℓ ↔ x ∈ C.relations ℓ ∧ ∀ i, σ (x i) = ℓ i := by
  simp only [violated, Finset.mem_filter]

/-- Total actual violated clause count, including all distinct assignments. -/
def violationCount [Fintype L] (C : System k V L) (σ : V → L) : ℕ :=
  ∑ ℓ, (C.violated σ ℓ).card

theorem satisfies_iff_no_violations (C : System k V L) (σ : V → L) :
    C.Satisfies σ ↔ ∀ ℓ, C.violated σ ℓ = ∅ := by
  constructor
  · intro h ℓ
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx, heq⟩ := (mem_violated C σ ℓ x).mp hx
    obtain ⟨i, hi⟩ := h ℓ x hx
    exact hi (heq i)
  · intro h ℓ x hx
    by_contra hn
    push Not at hn
    have hm := (mem_violated C σ ℓ x).mpr ⟨hx, hn⟩
    rw [h ℓ] at hm
    exact Finset.notMem_empty _ hm

end System
end SingletonTransfer.FiniteCSP
