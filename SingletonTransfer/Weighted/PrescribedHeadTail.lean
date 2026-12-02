module

public import SingletonTransfer.Weighted.PrescribedInjectionRestriction
public import SingletonTransfer.Weighted.ChannelCorrelation

/-! # Actual head–tail disintegration for an arbitrary retained free list -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PrescribedInjection

open WeightedKernel Reduced.Sampling

universe u v

variable {P : Type u} {X : Type v} [Fintype P] [Fintype X]
  [DecidableEq P] [DecidableEq X] {S : Finset P} (a : S ↪ X) {m : ℕ}

def consFreeEmbedding (p : FreePos S) (u : Fin m ↪ FreePos S)
    (hp : ∀ j, u j ≠ p) : Fin (m + 1) ↪ FreePos S where
  toFun := Fin.cons p u
  inj' := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (hp _ hij.symm).elim
    · exact (hp _ hij).elim
    · exact congrArg Fin.succ (u.injective hij)

theorem mean_free_times_retained_tail (hPX : Fintype.card P ≤ Fintype.card X)
    (p : FreePos S) (u : Fin m ↪ FreePos S) (hp : ∀ j, u j ≠ p)
    (f : FreeVal a → ℝ) (g : (Fin m ↪ FreeVal a) → ℝ) :
    mean (uniformWeight (Completions a))
        (fun e => f (restrict a e p) * g (u.trans (restrict a e))) =
      mean (uniformWeight (Fin m ↪ FreeVal a))
        (fun b => InjectionChannel.outsideMean f b * g b) := by
  have h := mean_free_head_times_tail a hPX (consFreeEmbedding p u hp) f g
  have he (e : Completions a) :
      (InjectionChannel.splitEquiv ((consFreeEmbedding p u hp).trans (restrict a e))).1 =
        u.trans (restrict a e) := by
    apply Function.Embedding.ext
    intro j
    rfl
  have hzero : consFreeEmbedding p u hp 0 = p := rfl
  simpa only [he, hzero] using h

theorem mean_fixed_times_retained_tail (hPX : Fintype.card P ≤ Fintype.card X)
    (p : S) (u : Fin m ↪ FreePos S)
    (f : X → ℝ) (g : (Fin m ↪ FreeVal a) → ℝ) :
    mean (uniformWeight (Completions a))
        (fun e => f (e.val p.val) * g (u.trans (restrict a e))) =
      f (a p) * mean (uniformWeight (Fin m ↪ FreeVal a)) g := by
  have he (e : Completions a) : f (e.val p.val) = f (a p) := congrArg f (e.property p)
  simp only [he]
  rw [mean_const_mul, mean_restrict_free a hPX u g]

end SingletonTransfer.PrescribedInjection
