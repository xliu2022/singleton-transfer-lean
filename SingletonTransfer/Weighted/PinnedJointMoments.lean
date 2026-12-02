module

public import SingletonTransfer.Weighted.PinnedProductChannel
public import SingletonTransfer.Weighted.PinnedProductMarginals

/-! # Actual simultaneous membership estimates under all prescribed pins -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PinnedProduct

open Finset WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v

variable {k : ℕ} {I : Type u} {X : Type v}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def jointValue (pins : Fin k ↪ I × X) (R : Finset (Fin k))
    (f : Fin k → (I → X) → ℝ) (a : Sample pins) : ℝ :=
  ∏ p ∈ R, f p (point pins a p)

def tailValue (pins : Fin k ↪ I × X) (R : Finset (Fin k))
    (f : Fin k → (I → X) → ℝ) (b : Tail pins R) : ℝ :=
  ∏ p : R, f p.val (readTailPoint pins R b p)

def jointMean (pins : Fin k ↪ I × X) (R : Finset (Fin k))
    (f : Fin k → (I → X) → ℝ) : ℝ := mean (weight pins) (jointValue pins R f)

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem tailValue_sampledTail (pins : Fin k ↪ I × X) (R : Finset (Fin k))
    (f : Fin k → (I → X) → ℝ) (a : Sample pins) :
    tailValue pins R f (sampledTail pins R a) = jointValue pins R f a := by
  simp only [tailValue, readTailPoint_sampledTail, jointValue]
  exact Finset.prod_coe_sort R (fun p => f p (point pins a p))

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem tailValue_nonneg (pins : Fin k ↪ I × X) (R : Finset (Fin k))
    (f : Fin k → (I → X) → ℝ) (hf0 : ∀ p x, 0 ≤ f p x) (b : Tail pins R) :
    0 ≤ tailValue pins R f b := Finset.prod_nonneg fun _ _ => hf0 _ _

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem tailValue_le_one (pins : Fin k ↪ I × X) (R : Finset (Fin k))
    (f : Fin k → (I → X) → ℝ) (hf0 : ∀ p x, 0 ≤ f p x) (hf1 : ∀ p x, f p x ≤ 1)
    (b : Tail pins R) : tailValue pins R f b ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => hf0 _ _) (fun _ _ => hf1 _ _)

theorem jointMean_product_abs_le (pins : Fin k ↪ I × X) (hn : 0 < Fintype.card X)
    (hnk : 4 * k ≤ Fintype.card X) (R : Finset (Fin k))
    (f : Fin k → (I → X) → ℝ) (hf0 : ∀ p x, 0 ≤ f p x) (hf1 : ∀ p x, f p x ≤ 1) :
    |jointMean pins R f - ∏ p ∈ R, mean (weight pins) (fun a => f p (point pins a p))| ≤
      (R.card : ℝ) * (2 * (k : ℝ) / Fintype.card X) := by
  have horder : k ≤ Fintype.card X := by omega
  have hprob := weight_probability pins horder
  let ε : ℝ := 2 * (k : ℝ) / Fintype.card X
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  induction R using Finset.induction_on with
  | empty =>
    have hz : jointValue pins ∅ f = fun _ => 1 := by funext a; simp [jointValue]
    rw [jointMean, hz, mean_const hprob]
    simp
  | @insert p R hp ih =>
    let b := mean (weight pins) (fun a => f p (point pins a p))
    have hb0 : 0 ≤ b := mean_nonneg hprob.1 (fun a => hf0 p _)
    have hb1 : b ≤ 1 := (mean_mono hprob.1 (fun a => hf1 p _)).trans_eq (mean_const hprob 1)
    have hcorr := head_tail_correlation pins hn hnk p R hp (f p) (tailValue pins R f)
      (hf0 p) (hf1 p) (tailValue_nonneg pins R f hf0) (tailValue_le_one pins R f hf0 hf1)
    have hhead : jointMean pins (insert p R) f =
        mean (weight pins) (fun a => f p (point pins a p) * tailValue pins R f (sampledTail pins R a)) := by
      unfold jointMean
      apply congrArg (mean (weight pins))
      funext a
      rw [tailValue_sampledTail]
      exact prod_insert hp
    rw [← hhead] at hcorr
    simp_rw [tailValue_sampledTail] at hcorr
    change |jointMean pins (insert p R) f - b * jointMean pins R f| ≤ ε at hcorr
    have hscaled : |b * (jointMean pins R f -
        ∏ p ∈ R, mean (weight pins) (fun a => f p (point pins a p)))| ≤ (R.card : ℝ) * ε := by
      rw [abs_mul, abs_of_nonneg hb0]
      calc
        _ ≤ b * ((R.card : ℝ) * ε) := mul_le_mul_of_nonneg_left ih hb0
        _ ≤ 1 * ((R.card : ℝ) * ε) :=
          mul_le_mul_of_nonneg_right hb1 (mul_nonneg (Nat.cast_nonneg _) hε)
        _ = _ := one_mul _
    rw [prod_insert hp, card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
    change |jointMean pins (insert p R) f - b *
      ∏ p ∈ R, mean (weight pins) (fun a => f p (point pins a p))| ≤ ((R.card : ℝ) + 1) * ε
    calc
      _ = |(jointMean pins (insert p R) f - b * jointMean pins R f) +
          b * (jointMean pins R f - ∏ p ∈ R, mean (weight pins) (fun a => f p (point pins a p)))| := by
        congr 1
        ring
      _ ≤ |jointMean pins (insert p R) f - b * jointMean pins R f| +
          |b * (jointMean pins R f - ∏ p ∈ R, mean (weight pins) (fun a => f p (point pins a p)))| :=
        abs_add_le _ _
      _ ≤ ε + (R.card : ℝ) * ε := add_le_add hcorr hscaled
      _ = _ := by ring

end SingletonTransfer.PinnedProduct
