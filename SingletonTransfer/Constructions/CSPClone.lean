module

public import SingletonTransfer.Constructions.MixedCSP

/-! Genuine constraint clones and pullback of shared local assignments. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

universe u v w
attribute [local instance] Classical.propDecidable

variable {k h : ℕ} {V : Type u} {W : Type v} {L : Type w}

namespace System

variable [DecidableEq V] [Fintype W]

/-- Every lift of an actual source clause is an actual cloned clause. -/
def clone (C : System k V L) (f : W → V) : System k W L where
  relations ℓ := Finset.univ.filter fun x => f ∘ x ∈ C.relations ℓ
  injective := by
    intro ℓ x hx i j hij
    exact C.injective ℓ (f ∘ x) (Finset.mem_filter.mp hx).2 (congrArg f hij)

@[simp] theorem mem_clone (C : System k V L) (f : W → V)
    (ℓ : Fin k → L) (x : Fin k → W) :
    x ∈ (C.clone f).relations ℓ ↔ f ∘ x ∈ C.relations ℓ := by
  simp only [clone, Finset.mem_filter, Finset.mem_univ, true_and]

theorem clone_hom (C : System k V L) (f : W → V) : (C.clone f).Hom C f :=
  fun ℓ x hx => (mem_clone C f ℓ x).mp hx

omit [Fintype W] in
/-- Local satisfiability pulls back under an actual constraint homomorphism,
including clones with several distinct variables over one original variable. -/
theorem LocallySatisfiable.pullback {C : System k V L} {D : System k W L} {M : ℕ}
    (hC : C.LocallySatisfiable M) {f : W → V} (hf : D.Hom C f) :
    D.LocallySatisfiable M := by
  intro S hS
  obtain ⟨σ,hσ⟩ := hC (S.image f) (Finset.card_image_le.trans hS)
  refine ⟨σ ∘ f, ?_⟩
  intro ℓ x hx hxs
  exact hσ ℓ (fun i => f (x i)) (hf ℓ x hx)
    (fun i => Finset.mem_image.mpr ⟨x i, hxs i, rfl⟩)

end System

namespace MixedSystem

variable [DecidableEq V] [Fintype W]

def clone (C : MixedSystem h V L) (f : W → V) : MixedSystem h W L :=
  fun r => (C r).clone f

/-- A single local assignment handles all cloned arities simultaneously. -/
theorem LocallySatisfiable.clone {C : MixedSystem h V L} {M : ℕ}
    (hC : C.LocallySatisfiable M) (f : W → V) : (C.clone f).LocallySatisfiable M := by
  intro S hS
  obtain ⟨σ,hσ⟩ := hC (S.image f) (Finset.card_image_le.trans hS)
  refine ⟨σ ∘ f, ?_⟩
  intro r ℓ x hx hxs
  exact hσ r ℓ (fun i => f (x i)) ((System.mem_clone (C r) f ℓ x).mp hx)
    (fun i => Finset.mem_image.mpr ⟨x i,hxs i,rfl⟩)

end MixedSystem
end SingletonTransfer.FiniteCSP
