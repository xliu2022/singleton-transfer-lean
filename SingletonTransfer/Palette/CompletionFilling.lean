module

public import SingletonTransfer.Palette.UniformCompletionSections
public import SingletonTransfer.Regularity.ProductCutMeanAbsolute
public import SingletonTransfer.Regularity.TypeMapCollisions

/-!
# Filling the exceptional completion lines

Filling every low-degree line gives full completion degree. If only an
alpha fraction of input pairs are exceptional in each position, the
actual uniform absolute error is at most three alpha.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel Regularity Regularity.PartiteComplex

attribute [local instance] Classical.propDecidable
variable {M : ℕ}

def fillCompletionLines (P : Palette 3 (Fin M)) (D : ℝ) : Palette 3 (Fin M) where
  tuples := P.tuples ∪ Finset.univ.filter fun x =>
    ∃ i, uniformCompletionDegree P i (completionInputs i x) < D

@[simp] theorem mem_fillCompletionLines (P : Palette 3 (Fin M)) (D : ℝ) (x : Fin 3 → Fin M) :
    x ∈ (P.fillCompletionLines D).tuples ↔
      x ∈ P.tuples ∨ ∃ i, uniformCompletionDegree P i (completionInputs i x) < D := by
  simp only [fillCompletionLines, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

theorem subset_fillCompletionLines (P : Palette 3 (Fin M)) (D : ℝ) :
    P.tuples ⊆ (P.fillCompletionLines D).tuples :=
  fun x hx => (mem_fillCompletionLines P D x).mpr (Or.inl hx)

theorem fillCompletionLines_degree (P : Palette 3 (Fin M)) (hM : 0 < M)
    {D : ℝ} (hD : D ≤ 1) (i : Fin 3) (x : Fin 3 → Fin M) :
    D ≤ mean (uniformFinWeight M)
      (fun v => indicator (P.fillCompletionLines D).tuples (Function.update x i v)) := by
  have hprob := isProbabilityWeight_uniformFinWeight hM
  by_cases hbad : uniformCompletionDegree P i (completionInputs i x) < D
  · have hfilled (v : Fin M) : Function.update x i v ∈ (P.fillCompletionLines D).tuples := by
      apply (mem_fillCompletionLines P D _).mpr
      apply Or.inr
      refine ⟨i, ?_⟩
      have he : completionInputs i (Function.update x i v) = completionInputs i x := by
        apply (completionInputs_eq_iff _ _ _).mpr
        intro j hj
        exact Function.update_of_ne hj v x
      rwa [he]
    have he : (fun v => indicator (P.fillCompletionLines D).tuples (Function.update x i v)) =
        fun _ : Fin M => (1 : ℝ) := by
      funext v
      exact ite_eq_left (hfilled v)
    rw [he, mean_const hprob]
    exact hD
  · apply (le_of_not_gt hbad).trans
    rw [uniformCompletionDegree_eq_updated_mean]
    apply mean_mono hprob.1
    intro v
    by_cases hv : Function.update x i v ∈ P.tuples
    · simp only [indicator, hv, P.subset_fillCompletionLines D hv, ite_true, le_refl]
    · simp only [indicator, hv, ite_false]
      split_ifs <;> norm_num

theorem mean_abs_fillCompletionLines_sub_le (P : Palette 3 (Fin M)) (hM : 0 < M)
    {D α : ℝ}
    (hbad : ∀ i : Fin 3, ((Finset.univ.filter fun a : Fin 2 → Fin M =>
      uniformCompletionDegree P i a < D).card : ℝ) ≤ α * (M : ℝ) ^ 2) :
    mean (piWeight (fun _ : Fin 3 => uniformFinWeight M))
      (fun x => |indicator (P.fillCompletionLines D).tuples x - indicator P.tuples x|) ≤ 3 * α := by
  let B (i : Fin 3) := Finset.univ.filter fun a : Fin 2 → Fin M => uniformCompletionDegree P i a < D
  let E (i : Fin 3) := Finset.univ.filter fun x : Fin 3 → Fin M => completionInputs i x ∈ B i
  have hEnonneg (i : Fin 3) (x : Fin 3 → Fin M) : 0 ≤ indicator (E i) x := by
    unfold indicator
    split_ifs <;> norm_num
  have hpoint (x : Fin 3 → Fin M) :
      |indicator (P.fillCompletionLines D).tuples x - indicator P.tuples x| ≤
        ∑ i : Fin 3, indicator (E i) x := by
    by_cases hx : x ∈ P.tuples
    · simp only [indicator, hx, P.subset_fillCompletionLines D hx, ite_true, sub_self, abs_zero]
      exact Finset.sum_nonneg fun i _ => hEnonneg i x
    · by_cases hbadx : ∃ i, uniformCompletionDegree P i (completionInputs i x) < D
      · have hfill := (mem_fillCompletionLines P D x).mpr (Or.inr hbadx)
        obtain ⟨i, hi⟩ := hbadx
        have hE : x ∈ E i := by
          simp only [E, B, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hi
        have hsum := Finset.single_le_sum (f := fun j : Fin 3 => indicator (E j) x)
          (fun j _ => hEnonneg j x) (Finset.mem_univ i)
        simpa only [indicator, hx, hfill, hE, ite_true, ite_false, sub_zero, abs_one] using hsum
      · have hfill : x ∉ (P.fillCompletionLines D).tuples := by
          simpa only [mem_fillCompletionLines, hx, false_or] using hbadx
        simp only [indicator, hx, hfill, ite_false, sub_self, abs_zero]
        exact Finset.sum_nonneg fun i _ => hEnonneg i x
  have hline (i : Fin 3) : mean (piWeight (fun _ : Fin 3 => uniformFinWeight M))
      (indicator (E i)) ≤ α := by
    rw [mean_uniform_indicator_positions, Fintype.card_fin]
    change ((Finset.univ.filter fun x : Fin 3 → Fin M => completionInputs i x ∈ B i).card : ℝ) /
      (M : ℝ) ^ 3 ≤ α
    rw [card_full_completion_union, Nat.cast_mul]
    apply (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hM) 3)).mpr
    calc
      (M : ℝ) * (B i).card ≤ (M : ℝ) * (α * (M : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hbad i) (Nat.cast_nonneg M)
      _ = α * (M : ℝ) ^ 3 := by ring
  have hm := mean_mono (isProbabilityWeight_pi
    (fun _ : Fin 3 => isProbabilityWeight_uniformFinWeight hM)).1 hpoint
  rw [mean_sum] at hm
  apply hm.trans
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hline i)

theorem fillCompletionLines_productCutBound (P : Palette 3 (Fin M)) (hM : 0 < M)
    {D α : ℝ}
    (hbad : ∀ i : Fin 3, ((Finset.univ.filter fun a : Fin 2 → Fin M =>
      uniformCompletionDegree P i a < D).card : ℝ) ≤ α * (M : ℝ) ^ 2) :
    ProductCutBound (fun _ : Fin 3 => uniformFinWeight M)
      (fun x => indicator (P.fillCompletionLines D).tuples x - indicator P.tuples x) (3 * α) :=
  productCutBound_of_mean_abs (fun _ => (isProbabilityWeight_uniformFinWeight hM).1)
    (mean_abs_fillCompletionLines_sub_le P hM hbad)

end SingletonTransfer.Palette
