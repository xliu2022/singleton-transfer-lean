module

public import SingletonTransfer.Weighted.PinnedProductTail
public import SingletonTransfer.Weighted.JointChannelTensor
public import SingletonTransfer.Weighted.ChannelCorrelation

/-! # Actual dimension-free pinned head–anchor correlation and variance -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PinnedProduct

open Finset WeightedKernel Reduced.Sampling PrescribedInjection WeightedChannel

universe u v

variable {k : ℕ} {I : Type u} {X : Type v}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def headWeight (pins : Fin k ↪ I × X) (p : Fin k) : (I → X) → ℝ :=
  piWeight (fun i => marginal (values pins i) p)

def anchorKernel (pins : Fin k ↪ I × X) (p : Fin k) (R : Finset (Fin k)) :
    Tail pins R → (I → X) → ℝ :=
  WeightedChannel.piKernel (fun i => retainedKernel (values pins i) p R)

theorem headWeight_probability (pins : Fin k ↪ I × X) (horder : k ≤ Fintype.card X)
    (p : Fin k) : Palette.IsProbabilityWeight (headWeight pins p) :=
  isProbabilityWeight_pi (fun i => marginal_probability (values pins i) (by simpa using horder) p)

theorem anchorKernel_stationary (pins : Fin k ↪ I × X) (horder : k ≤ Fintype.card X)
    (p : Fin k) (R : Finset (Fin k)) (hpR : p ∉ R) :
    Stationary (headWeight pins p) (tailWeight pins R) (anchorKernel pins p R) :=
  Stationary.pi (fun i => retainedKernel_stationary (values pins i) (by simpa using horder) p R hpR)

theorem anchorKernel_nonneg (pins : Fin k ↪ I × X) (horder : k ≤ Fintype.card X)
    (p : Fin k) (R : Finset (Fin k)) (hpR : p ∉ R) (b : Tail pins R) (x : I → X) :
    0 ≤ anchorKernel pins p R b x :=
  WeightedChannel.piKernel_nonneg (fun i => retainedKernel_nonneg
    (values pins i) (by simpa using horder) p R hpR) b x

theorem anchorKernel_bound (pins : Fin k ↪ I × X) (hn : 0 < Fintype.card X)
    (hnk : 4 * k ≤ Fintype.card X) (p : Fin k) (R : Finset (Fin k)) (hpR : p ∉ R) :
    MeanZeroBound (headWeight pins p) (tailWeight pins R) (anchorKernel pins p R)
      (2 * (k : ℝ) / Fintype.card X) := by
  have horder : k ≤ Fintype.card X := by omega
  apply WeightedChannel.meanZeroBound_pi
    (fun i => marginal_probability (values pins i) (by simpa using horder) p)
    (fun i => retained_probability (values pins i) (by simpa using horder) R)
    (fun i => retainedKernel_stationary (values pins i) (by simpa using horder) p R hpR)
    (fun i => retainedKernel_nonneg (values pins i) (by simpa using horder) p R hpR)
  intro i
  exact retainedKernel_meanZeroBound (values pins i) hn (by simp) hnk p R

theorem mean_head_tail (pins : Fin k ↪ I × X) (horder : k ≤ Fintype.card X)
    (p : Fin k) (R : Finset (Fin k)) (hpR : p ∉ R)
    (f : (I → X) → ℝ) (g : Tail pins R → ℝ) :
    mean (weight pins) (fun a => f (point pins a p) * g (sampledTail pins R a)) =
      mean (tailWeight pins R)
        (fun b => apply (headWeight pins p) (anchorKernel pins p R) f b * g b) :=
  mean_product_head_tail_of_joint
    (fun i => uniformWeight (Completions (values pins i)))
    (fun i => marginal (values pins i) p)
    (fun i => uniformWeight (Fin (retainedCount (positions pins i) R) ↪ FreeVal (values pins i)))
    (fun i => retainedKernel (values pins i) p R)
    (fun i e => e.val p) (fun i e => retained (values pins i) R e)
    (fun i => retainedKernel_joint (values pins i) (by simpa using horder) p R hpR) f g

theorem head_tail_correlation (pins : Fin k ↪ I × X) (hn : 0 < Fintype.card X)
    (hnk : 4 * k ≤ Fintype.card X) (p : Fin k) (R : Finset (Fin k)) (hpR : p ∉ R)
    (f : (I → X) → ℝ) (g : Tail pins R → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ b, 0 ≤ g b) (hg1 : ∀ b, g b ≤ 1) :
    |mean (weight pins) (fun a => f (point pins a p) * g (sampledTail pins R a)) -
      mean (weight pins) (fun a => f (point pins a p)) *
        mean (weight pins) (fun a => g (sampledTail pins R a))| ≤
      2 * (k : ℝ) / Fintype.card X := by
  have horder : k ≤ Fintype.card X := by omega
  rw [mean_head_tail pins horder p R hpR, mean_point, mean_sampledTail pins horder]
  exact (anchorKernel_bound pins hn hnk p R hpR).correlation_abs_le
    (headWeight_probability pins horder p) (tailWeight_probability pins horder R)
    (anchorKernel_stationary pins horder p R hpR) (by positivity) f g hf0 hf1 hg0 hg1

end SingletonTransfer.PinnedProduct
