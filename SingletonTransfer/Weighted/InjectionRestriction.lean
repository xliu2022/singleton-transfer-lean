module

public import SingletonTransfer.Weighted.PrescribedInjection

/-! Restricting a uniform injection to any subset gives the exact uniform injection law. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.PrescribedInjection

open WeightedKernel Reduced.Sampling

universe u v
attribute [local instance] Classical.propDecidable
variable {P : Type u} {X : Type v} [Fintype P] [Fintype X]
  [DecidableEq P] [DecidableEq X]

def retain (R : Finset P) (e : P ↪ X) : R ↪ X :=
  ⟨fun p => e p.val,e.injective.comp Subtype.val_injective⟩

omit [Fintype P] [Fintype X] [DecidableEq P] [DecidableEq X] in
@[simp] theorem retain_apply (R : Finset P) (e : P ↪ X) (p : R) :
    retain R e p = e p.val := rfl

def restrictionSplit (R : Finset P) : (P ↪ X) ≃ (Σ a : R ↪ X, Completions a) where
  toFun e := ⟨retain R e,⟨e,fun _ => rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨a,e,he⟩ := p
    have ha : retain R e = a := by
      apply Function.Embedding.ext
      exact he
    subst a
    rfl

omit [Fintype P] [Fintype X] [DecidableEq P] [DecidableEq X] in
theorem retain_completion {R : Finset P} (a : R ↪ X) (e : Completions a) :
    retain R e.val = a := by
  apply Function.Embedding.ext
  exact e.property

theorem mean_retain (R : Finset P) (hPX : Fintype.card P ≤ Fintype.card X)
    (f : (R ↪ X) → ℝ) :
    mean (uniformWeight (P ↪ X)) (fun e => f (retain R e)) =
      mean (uniformWeight (R ↪ X)) f := by
  let inst (a : R ↪ X) : Nonempty (Completions a) := nonempty_completions a hPX
  calc
    _ = mean (uniformWeight (Σ a : R ↪ X, Completions a))
        (fun p => f (retain R p.2.val)) :=
      (mean_uniform_equiv (restrictionSplit (X := X) R).symm
        (fun e : P ↪ X => f (retain R e))).symm
    _ = mean (uniformWeight (Σ a : R ↪ X, Completions a)) (fun p => f p.1) := by
      simp_rw [retain_completion]
    _ = mean (uniformWeight (R ↪ X))
        (fun a => mean (uniformWeight (Completions a)) (fun _ => f a)) :=
      mean_uniform_sigma_of_card (fun a => card_completions a) _
    _ = _ := by simp_rw [mean_const isProbabilityWeight_uniformWeight]

theorem pushWeight_retain (R : Finset P) (hPX : Fintype.card P ≤ Fintype.card X) :
    Palette.pushWeight (retain (X := X) R) (uniformWeight (P ↪ X)) = uniformWeight (R ↪ X) := by
  funext a
  let f : (R ↪ X) → ℝ := fun b => if b = a then 1 else 0
  have ht : mean (Palette.pushWeight (retain (X := X) R) (uniformWeight (P ↪ X))) f =
      mean (uniformWeight (R ↪ X)) f := by
    rw [mean_pushWeight]
    exact mean_retain R hPX f
  simpa [mean,f] using ht

end SingletonTransfer.PrescribedInjection
