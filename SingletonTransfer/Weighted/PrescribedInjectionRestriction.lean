module

public import SingletonTransfer.Weighted.PrescribedInjectionMarginals
public import SingletonTransfer.Weighted.InjectionRestrictionEmbedding

/-! Retained free positions of prescribed completions have their exact injection law. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.PrescribedInjection

open WeightedKernel Reduced.Sampling

universe u v w
attribute [local instance] Classical.propDecidable
variable {P : Type u} {X : Type v} {I : Type w}
  [Fintype P] [Fintype X] [Fintype I] [DecidableEq P] [DecidableEq X]
  {S : Finset P} (a : S ↪ X)

theorem free_card_le (hPX : Fintype.card P ≤ Fintype.card X) :
    Fintype.card (FreePos S) ≤ Fintype.card (FreeVal a) := by
  rw [card_freePos,card_freeVal]
  omega

theorem mean_retain_free (hPX : Fintype.card P ≤ Fintype.card X)
    (R : Finset (FreePos S)) (f : (R ↪ FreeVal a) → ℝ) :
    mean (uniformWeight (Completions a)) (fun e => f (retain R (restrict a e))) =
      mean (uniformWeight (R ↪ FreeVal a)) f := by
  calc
    _ = mean (uniformWeight (FreePos S ↪ FreeVal a)) (fun e => f (retain R e)) :=
      mean_uniform_equiv (completionEquiv a) (fun e => f (retain R e))
    _ = _ := mean_retain R (free_card_le a hPX) f

theorem mean_restrict_free (hPX : Fintype.card P ≤ Fintype.card X)
    (u : I ↪ FreePos S) (f : (I ↪ FreeVal a) → ℝ) :
    mean (uniformWeight (Completions a)) (fun e => f (u.trans (restrict a e))) =
      mean (uniformWeight (I ↪ FreeVal a)) f := by
  calc
    _ = mean (uniformWeight (FreePos S ↪ FreeVal a)) (fun e => f (u.trans e)) :=
      mean_uniform_equiv (completionEquiv a) (fun e => f (u.trans e))
    _ = _ := mean_restrict_embedding u (free_card_le a hPX) f

theorem mean_free_head_times_tail (hPX : Fintype.card P ≤ Fintype.card X)
    {m : ℕ} (u : Fin (m+1) ↪ FreePos S) (f : FreeVal a → ℝ)
    (g : (Fin m ↪ FreeVal a) → ℝ) :
    mean (uniformWeight (Completions a)) (fun e =>
      f (restrict a e (u 0)) * g (InjectionChannel.splitEquiv (u.trans (restrict a e))).1) =
      mean (uniformWeight (Fin m ↪ FreeVal a))
        (fun b => InjectionChannel.outsideMean f b * g b) := by
  have hm : m < Fintype.card (FreeVal a) := by
    have hc := (Fintype.card_le_of_embedding u).trans (free_card_le a hPX)
    rw [Fintype.card_fin] at hc
    omega
  calc
    _ = mean (uniformWeight (Fin (m+1) ↪ FreeVal a))
        (fun e => f (e 0) * g (InjectionChannel.splitEquiv e).1) :=
      mean_restrict_free a hPX u _
    _ = _ := InjectionChannel.mean_head_times_tail hm f g

end SingletonTransfer.PrescribedInjection
