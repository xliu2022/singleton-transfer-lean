module

public import SingletonTransfer.Weighted.PinnedProductSampling
public import SingletonTransfer.Weighted.PrescribedRetainedChannel

/-! # Actual retained-anchor laws in the simultaneous pinned experiment -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PinnedProduct

open Finset WeightedKernel Reduced.Sampling PrescribedInjection

universe u v

variable {k : ℕ} {I : Type u} {X : Type v}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

abbrev Tail (pins : Fin k ↪ I × X) (R : Finset (Fin k)) :=
  ∀ i, Fin (retainedCount (positions pins i) R) ↪ FreeVal (values pins i)

def sampledTail (pins : Fin k ↪ I × X) (R : Finset (Fin k)) (a : Sample pins) : Tail pins R :=
  fun i => retained (values pins i) R (a i)

def tailWeight (pins : Fin k ↪ I × X) (R : Finset (Fin k)) : Tail pins R → ℝ :=
  piWeight (fun i => uniformWeight
    (Fin (retainedCount (positions pins i) R) ↪ FreeVal (values pins i)))

def readTailPoint (pins : Fin k ↪ I × X) (R : Finset (Fin k))
    (b : Tail pins R) (p : R) : I → X :=
  fun i => readRetained (values pins i) R (b i) p

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem readTailPoint_sampledTail (pins : Fin k ↪ I × X) (R : Finset (Fin k))
    (a : Sample pins) (p : R) :
    readTailPoint pins R (sampledTail pins R a) p = point pins a p.val := by
  funext i
  exact readRetained_retained (values pins i) R (a i) p

theorem tailWeight_probability (pins : Fin k ↪ I × X) (horder : k ≤ Fintype.card X)
    (R : Finset (Fin k)) : Palette.IsProbabilityWeight (tailWeight pins R) :=
  isProbabilityWeight_pi (fun i => retained_probability (values pins i) (by simpa using horder) R)

theorem mean_sampledTail (pins : Fin k ↪ I × X) (horder : k ≤ Fintype.card X)
    (R : Finset (Fin k)) (g : Tail pins R → ℝ) :
    mean (weight pins) (fun a => g (sampledTail pins R a)) = mean (tailWeight pins R) g := by
  classical
  have hpush (i : I) : Palette.pushWeight (retained (values pins i) R)
      (uniformWeight (Completions (values pins i))) =
      uniformWeight (Fin (retainedCount (positions pins i) R) ↪ FreeVal (values pins i)) := by
    funext b
    have h := mean_retained (values pins i) (by simpa using horder) R
      (fun c => if c = b then 1 else 0)
    calc
      _ = mean (uniformWeight (Completions (values pins i)))
          (fun e => if retained (values pins i) R e = b then 1 else 0) := by
        simp only [Palette.pushWeight, Finset.sum_filter, mean, mul_ite, mul_one, mul_zero]
        apply Finset.sum_congr rfl
        intro e _
        split_ifs <;> rfl
      _ = _ := h.trans (by simp [mean])
  have htotal : Palette.pushWeight (sampledTail pins R) (weight pins) = tailWeight pins R := by
    unfold sampledTail weight tailWeight
    rw [pushWeight_pi_map]
    simp only [hpush]
  exact (mean_pushWeight (sampledTail pins R) (weight pins) g).symm.trans
    (congrArg (fun w => mean w g) htotal)

end SingletonTransfer.PinnedProduct
