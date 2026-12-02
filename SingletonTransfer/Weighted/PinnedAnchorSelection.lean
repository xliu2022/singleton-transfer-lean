module

public import SingletonTransfer.Weighted.PinnedAnchorEvents
public import SingletonTransfer.Weighted.PinnedConditionalProduct
public import SingletonTransfer.Weighted.ChannelLowerThreshold
public import SingletonTransfer.Weighted.FiniteEventSelection

/-! # Selecting actual pinned anchors with two large conditional sections -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PinnedProduct

open Finset WeightedKernel Reduced.Sampling

universe u v

variable {k : ℕ} {I : Type u} {X : Type v}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

theorem exists_anchor_with_large_sections (pins : Fin k ↪ I × X)
    (hn : 0 < Fintype.card X) (hnk : 4 * k ≤ Fintype.card X)
    (R : Finset (Fin k)) (p q : Fin k) (hpR : p ∉ R) (hqR : q ∉ R)
    (A : Fin k → Finset (I → X)) {τ : ℝ} (hτ : 0 < τ)
    (hheavy : ∀ j, τ ≤ coordinateMean (fun _ : I => uniformWeight X)
      (indicator (A j)) (pins j).1 (pins j).2)
    (herr : 2 * (k : ℝ) / Fintype.card X ≤ τ / 4)
    (hbudget : 2 * (2 * (k : ℝ) / Fintype.card X) ^ 2 / (τ / 4) ^ 2 <
      (τ - 2 * (k : ℝ) / Fintype.card X) ^ R.card -
        (R.card : ℝ) * (2 * (k : ℝ) / Fintype.card X)) :
    ∃ b : Tail pins R,
      (∀ j : R, readTailPoint pins R b j ∈ A j.val) ∧
      τ / 2 ≤ mean (conditionalWeight pins p R b) (indicator (A p)) ∧
      τ / 2 ≤ mean (conditionalWeight pins q R b) (indicator (A q)) := by
  classical
  have horder : k ≤ Fintype.card X := by omega
  have hf0 (j : Fin k) (x : I → X) : 0 ≤ indicator (A j) x := by
    unfold indicator; split_ifs <;> norm_num
  have hf1 (j : Fin k) (x : I → X) : indicator (A j) x ≤ 1 := by
    unfold indicator; split_ifs <;> norm_num
  let bad (j : Fin k) := univ.filter (fun b : Tail pins R =>
    WeightedChannel.apply (headWeight pins j) (anchorKernel pins j R) (indicator (A j)) b < τ / 2)
  have hbad (j : Fin k) (hj : j ∉ R) :
      mass (tailWeight pins R) (bad j) ≤
        (2 * (k : ℝ) / Fintype.card X) ^ 2 / (τ / 4) ^ 2 := by
    apply (anchorKernel_bound pins hn hnk j R hj).lower_tail_gap_le
      (headWeight_probability pins horder j) (tailWeight_probability pins horder R).1
      (anchorKernel_stationary pins horder j R hj) _ (hf0 j) (hf1 j) (by positivity)
    have hm := mean_point_ge_section_sub pins horder j _ (hf0 j) (hf1 j) (hheavy j)
    rw [mean_point] at hm
    change τ / 2 + τ / 4 ≤ mean (headWeight pins j) (indicator (A j))
    change τ - 2 * (k : ℝ) / Fintype.card X ≤
      mean (headWeight pins j) (indicator (A j)) at hm
    linarith
  have hgood := anchorEvent_mass_lower pins hn hnk R A
    (show 0 ≤ τ - 2 * (k : ℝ) / Fintype.card X by linarith) (fun j _ => hheavy j)
  obtain ⟨b, hb, hp, hq⟩ := exists_mem_outside_two_of_mass
    (tailWeight_probability pins horder R).1 (anchorEvent pins R A) (bad p) (bad q)
    (show mass (tailWeight pins R) (bad p) + mass (tailWeight pins R) (bad q) <
        mass (tailWeight pins R) (anchorEvent pins R A) by
      have hbp := hbad p hpR
      have hbq := hbad q hqR
      rw [mul_div_assoc] at hbudget
      linarith)
  refine ⟨b, (mem_anchorEvent pins R A b).mp hb, ?_, ?_⟩
  · have h : ¬ WeightedChannel.apply (headWeight pins p) (anchorKernel pins p R)
        (indicator (A p)) b < τ / 2 := by simpa only [bad, mem_filter, mem_univ, true_and] using hp
    rw [apply_anchorKernel_eq_conditionalMean pins horder p R hpR] at h
    exact le_of_not_gt h
  · have h : ¬ WeightedChannel.apply (headWeight pins q) (anchorKernel pins q R)
        (indicator (A q)) b < τ / 2 := by simpa only [bad, mem_filter, mem_univ, true_and] using hq
    rw [apply_anchorKernel_eq_conditionalMean pins horder q R hqR] at h
    exact le_of_not_gt h

end SingletonTransfer.PinnedProduct
