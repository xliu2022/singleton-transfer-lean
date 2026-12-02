module

public import SingletonTransfer.Weighted.ExactInjectionChannel
public import SingletonTransfer.Weighted.InjectionAnchorEvents

/-! # The sharp number of correlation errors in an injection sample

The one-position law is exactly uniform. Consequently peeling an ordered
sample of size `s` incurs only `s - 1` correlation errors.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.InjectionChannel

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

theorem jointMean_product_abs_le_exact {s : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (horder : ∀ i, s ≤ Fintype.card (X i))
    (herr : ∀ j < s, ∀ i, exactError j (Fintype.card (X i)) ≤ ε)
    (f : Fin s → (∀ i, X i) → ℝ)
    (hf0 : ∀ j x, 0 ≤ f j x) (hf1 : ∀ j x, f j x ≤ 1) :
    |jointMean f - ∏ j, mean (piWeight (fun i => uniformWeight (X i))) (f j)| ≤
      ((s - 1 : ℕ) : ℝ) * ε := by
  induction s with
  | zero =>
    have hh := jointMean_product_abs_le (by norm_num : (0 : ℝ) ≤ 0) horder
      (fun j hj => by omega) f hf0 hf1
    simpa only [Nat.zero_sub, Nat.cast_zero, zero_mul] using hh
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst m
      have hh := jointMean_product_abs_le (by norm_num : (0 : ℝ) ≤ 0) horder
        (by
          intro j hj i
          have hj0 : j = 0 := by omega
          subst j
          simp [error]) f hf0 hf1
      simpa only [Nat.add_sub_cancel, Nat.cast_zero, zero_mul, mul_zero] using hh
    have hm (i : ι) : m < Fintype.card (X i) :=
      lt_of_lt_of_le (Nat.lt_succ_self m) (horder i)
    let instVertex (i : ι) : Nonempty (X i) :=
      Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hm i))
    let instAnchor (i : ι) : Nonempty (Fin m ↪ X i) :=
      Function.Embedding.nonempty_of_card_le (by simpa using (hm i).le)
    let μ := piWeight (fun i => uniformWeight (X i))
    let ν := piWeight (fun i => uniformWeight (Fin m ↪ X i))
    let g := jointValue (fun j : Fin m => f j.succ)
    have hμ : Palette.IsProbabilityWeight μ :=
      isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight)
    have hν : Palette.IsProbabilityWeight ν :=
      isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight)
    have hstat := WeightedChannel.Stationary.pi (fun i =>
      stationary (J := Fin m) (X := X i) (by simpa using hm i))
    have hbound := exact_meanZeroBound_pi hm (herr m (Nat.lt_succ_self m))
    have hcorr := hbound.correlation_abs_le hμ hν hstat hε (f 0) g
      (hf0 0) (hf1 0) (jointValue_nonneg (fun j => hf0 j.succ))
      (jointValue_le_one (fun j => hf0 j.succ) (fun j => hf1 j.succ))
    have hcorr' : |jointMean f - mean μ (f 0) * jointMean (fun j : Fin m => f j.succ)| ≤ ε := by
      rw [jointMean_succ hm]
      exact hcorr
    have htail := ih (fun i => (hm i).le)
      (fun j hj => herr j (Nat.lt_trans hj (Nat.lt_succ_self m)))
      (fun j : Fin m => f j.succ) (fun j => hf0 j.succ) (fun j => hf1 j.succ)
    have hhead0 : 0 ≤ mean μ (f 0) := mean_nonneg hμ.1 (hf0 0)
    have hhead1 : mean μ (f 0) ≤ 1 :=
      (mean_mono hμ.1 (hf1 0)).trans_eq (mean_const hμ 1)
    have hscaled : |mean μ (f 0) *
        (jointMean (fun j : Fin m => f j.succ) - ∏ j : Fin m, mean μ (f j.succ))| ≤
          ((m - 1 : ℕ) : ℝ) * ε := by
      rw [abs_mul, abs_of_nonneg hhead0]
      calc
        _ ≤ mean μ (f 0) * (((m - 1 : ℕ) : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left htail hhead0
        _ ≤ 1 * (((m - 1 : ℕ) : ℝ) * ε) :=
          mul_le_mul_of_nonneg_right hhead1 (mul_nonneg (Nat.cast_nonneg _) hε)
        _ = _ := one_mul _
    rw [Fin.prod_univ_succ]
    calc
      _ = |(jointMean f - mean μ (f 0) * jointMean (fun j : Fin m => f j.succ)) +
          mean μ (f 0) * (jointMean (fun j : Fin m => f j.succ) -
            ∏ j : Fin m, mean μ (f j.succ))| := by congr 1; ring
      _ ≤ |jointMean f - mean μ (f 0) * jointMean (fun j : Fin m => f j.succ)| +
          |mean μ (f 0) * (jointMean (fun j : Fin m => f j.succ) -
            ∏ j : Fin m, mean μ (f j.succ))| := abs_add_le _ _
      _ ≤ ε + ((m - 1 : ℕ) : ℝ) * ε := add_le_add hcorr' hscaled
      _ = (((m + 1 - 1 : ℕ)) : ℝ) * ε := by
        rw [Nat.add_sub_cancel, Nat.cast_sub (show 1 ≤ m by omega)]
        push_cast
        ring

/-- Manuscript Lemma 4.10: the exact common-order injection error. -/
theorem jointMean_common_order_abs_le {s n : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    (hcard : ∀ i, Fintype.card (X i) = n)
    (f : Fin s → (∀ i, X i) → ℝ)
    (hf0 : ∀ j x, 0 ≤ f j x) (hf1 : ∀ j x, f j x ≤ 1) :
    |jointMean f - ∏ j, mean (piWeight (fun i => uniformWeight (X i))) (f j)| ≤
      ((s - 1 : ℕ) : ℝ) * exactError (s - 1) n := by
  apply jointMean_product_abs_le_exact (exactError_nonneg _ _)
    (fun i => (hcard i).symm ▸ hsn)
  · intro j hj i
    rw [hcard i]
    exact exactError_mono (by omega) (by omega)
  · exact hf0
  · exact hf1

theorem anchorEvent_mass_lower_exact {s : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (horder : ∀ i, s ≤ Fintype.card (X i))
    (herr : ∀ j < s, ∀ i, exactError j (Fintype.card (X i)) ≤ ε)
    (A : Fin s → Finset (∀ i, X i)) :
    (∏ j, mass (piWeight (fun i => uniformWeight (X i))) (A j)) -
      ((s - 1 : ℕ) : ℝ) * ε ≤
      mass (piWeight (fun i => uniformWeight (Fin s ↪ X i))) (anchorEvent A) := by
  classical
  have h0 (j : Fin s) (x : ∀ i, X i) : 0 ≤ indicator (A j) x := by
    by_cases hx : x ∈ A j <;> simp [indicator, hx]
  have h1 (j : Fin s) (x : ∀ i, X i) : indicator (A j) x ≤ 1 := by
    by_cases hx : x ∈ A j <;> simp [indicator, hx]
  have h := jointMean_product_abs_le_exact hε horder herr
    (fun j => indicator (A j)) h0 h1
  simp only [jointMean, jointValue_indicator_eq, mean_indicator] at h
  linarith [(abs_le.mp h).1]

end SingletonTransfer.InjectionChannel
