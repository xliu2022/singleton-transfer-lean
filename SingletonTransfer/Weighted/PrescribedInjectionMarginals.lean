module

public import SingletonTransfer.Weighted.PrescribedInjection

/-! Exact fixed and free marginals in the actual finite space of prescribed completions. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.PrescribedInjection

open WeightedKernel Reduced.Sampling

universe u v
attribute [local instance] Classical.propDecidable
variable {P : Type u} {X : Type v} [Fintype P] [Fintype X]
  [DecidableEq P] [DecidableEq X] {S : Finset P} (a : S ↪ X)

theorem mean_completions (f : (P ↪ X) → ℝ) :
    mean (uniformWeight (Completions a)) (fun e => f e.val) =
      mean (uniformWeight (FreePos S ↪ FreeVal a)) (fun e => f (assemble a e)) :=
  (mean_uniform_equiv (completionEquiv a).symm (fun e : Completions a => f e.val)).symm

theorem mean_fixed (hPX : Fintype.card P ≤ Fintype.card X) (p : S) (f : X → ℝ) :
    mean (uniformWeight (Completions a)) (fun e => f (e.val p.val)) = f (a p) := by
  let : Nonempty (Completions a) := nonempty_completions a hPX
  have he : (fun e : Completions a => f (e.val p.val)) = fun _ => f (a p) :=
    funext fun e => congrArg f (e.property p)
  rw [he,mean_const isProbabilityWeight_uniformWeight]

theorem mean_free (hPX : Fintype.card P ≤ Fintype.card X) (p : FreePos S) (f : X → ℝ) :
    mean (uniformWeight (Completions a)) (fun e => f (e.val p.val)) =
      mean (uniformWeight (FreeVal a)) (fun x => f x.val) := by
  let : Nonempty (FreePos S ↪ FreeVal a) := by
    obtain ⟨e⟩ := nonempty_completions a hPX
    exact ⟨completionEquiv a e⟩
  rw [mean_completions a (fun e : P ↪ X => f (e p.val))]
  simp_rw [assemble_free]
  exact mean_injection_evaluation p (fun x : FreeVal a => f x.val)

theorem pushWeight_free (hPX : Fintype.card P ≤ Fintype.card X) (p : FreePos S) :
    Palette.pushWeight (fun e : Completions a => e.val p.val) (uniformWeight (Completions a)) =
      Palette.pushWeight (Subtype.val : FreeVal a → X) (uniformWeight (FreeVal a)) := by
  funext x
  let f : X → ℝ := fun y => if y = x then 1 else 0
  have ht : mean (Palette.pushWeight (fun e : Completions a => e.val p.val)
      (uniformWeight (Completions a))) f =
      mean (Palette.pushWeight (Subtype.val : FreeVal a → X) (uniformWeight (FreeVal a))) f := by
    rw [mean_pushWeight,mean_pushWeight]
    exact mean_free a hPX p f
  simpa [mean,f] using ht

omit [Fintype P] [DecidableEq P] in
theorem mean_freeVal_eq_outsideMean (hSX : S.card < Fintype.card X) (f : X → ℝ) :
    mean (uniformWeight (FreeVal a)) (fun x => f x.val) = InjectionChannel.outsideMean f a := by
  have h := mean_uniform_equiv (InjectionChannel.remainingEquiv a)
    (fun x : InjectionChannel.remaining a => f x.val)
  exact h.trans (InjectionChannel.outsideMean_eq_mean_remaining (by
    simpa only [Fintype.card_coe] using hSX) f a).symm

end SingletonTransfer.PrescribedInjection
