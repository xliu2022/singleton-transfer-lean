module

public import Mathlib.Data.Finset.Card

/-!
# Gluing every higher-face label on a linear family of actual supports

A set of at least two vertices belongs to at most one member of a linear
support family. Arbitrary local face labels therefore extend to one global
assignment, with no compatibility premise.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.LinearFaceAssignments

universe u v w

variable {V : Type u} {E : Type v} [DecidableEq V]

theorem support_unique (A : E → Finset V)
    (hlinear : ∀ e f, e ≠ f → ((A e) ∩ A f).card ≤ 1)
    (F : Finset V) (hF : 2 ≤ F.card) {e f : E} (he : F ⊆ A e) (hf : F ⊆ A f) : e = f := by
  by_contra hne
  have hcard := (Finset.card_le_card (Finset.subset_inter he hf)).trans (hlinear e f hne)
  omega

theorem exists_global_assignment (A : E → Finset V)
    (hlinear : ∀ e f, e ≠ f → ((A e) ∩ A f).card ≤ 1)
    (C : Finset V → Type w) [∀ F, Nonempty (C F)]
    (cells : ∀ e F, F ⊆ A e → 2 ≤ F.card → C F) :
    ∃ labels : ∀ F, C F, ∀ e F (he : F ⊆ A e) (hF : 2 ≤ F.card),
      labels F = cells e F he hF := by
  classical
  let labels : ∀ F, C F := fun F =>
    if h : ∃ e, F ⊆ A e ∧ 2 ≤ F.card then cells h.choose F h.choose_spec.1 h.choose_spec.2
    else Classical.choice inferInstance
  refine ⟨labels, ?_⟩
  intro e F he hF
  have h : ∃ e, F ⊆ A e ∧ 2 ≤ F.card := ⟨e, he, hF⟩
  have heq : h.choose = e := support_unique A hlinear F hF h.choose_spec.1 he
  dsimp [labels]
  rw [dite_eq_left h]
  subst e
  rfl

end SingletonTransfer.LinearFaceAssignments
