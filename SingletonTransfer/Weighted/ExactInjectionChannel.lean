module

public import SingletonTransfer.Weighted.UniformInjectionExtension
public import SingletonTransfer.Weighted.InjectionChannelContraction
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The exact norm of averaging outside an ordered injection

The second moment is computed under the actual uniform injection law.
Splitting off one position proves the finite-population variance identity,
including the empty injection, before taking its square root.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.InjectionChannel

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

variable {X : Type u} [Fintype X] [DecidableEq X]

def exactError (m n : ℕ) : ℝ :=
  Real.sqrt ((m : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - m)))

theorem exactError_nonneg (m n : ℕ) : 0 ≤ exactError m n := Real.sqrt_nonneg _

@[simp] theorem exactError_zero (n : ℕ) : exactError 0 n = 0 := by
  simp [exactError]

theorem exactError_sq {m n : ℕ} (hm : m < n) :
    exactError m n ^ 2 = (m : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - m)) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hmn : (m : ℝ) < n := by exact_mod_cast hm
  exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg m)
    (mul_nonneg (sub_nonneg.mpr hn) (sub_pos.mpr hmn).le))

theorem exactError_mono {a b n : ℕ} (hab : a ≤ b) (hbn : b < n) :
    exactError a n ≤ exactError b n := by
  by_cases hn : 2 ≤ n
  · have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      linarith
    have hna : (0 : ℝ) < (n : ℝ) - a := sub_pos.mpr (by exact_mod_cast (lt_of_le_of_lt hab hbn))
    have hnb : (0 : ℝ) < (n : ℝ) - b := sub_pos.mpr (by exact_mod_cast hbn)
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hfrac : (a : ℝ) / ((n : ℝ) - a) ≤ (b : ℝ) / ((n : ℝ) - b) := by
      apply (div_le_div_iff₀ hna hnb).mpr
      have hp := mul_nonneg (sub_nonneg.mpr hab') (Nat.cast_nonneg n (α := ℝ))
      nlinarith only [hp]
    apply Real.sqrt_le_sqrt
    simpa only [div_mul_eq_div_div, mul_comm] using
      div_le_div_of_nonneg_right hfrac hn1.le
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb]

theorem outsideMean_eq_neg_sum {m : ℕ} (hm : m < Fintype.card X)
    (f : X → ℝ) (hf : mean (uniformWeight X) f = 0) (a : Fin m ↪ X) :
    outsideMean f a = -(∑ j, f (a j)) / ((Fintype.card X : ℝ) - m) := by
  rw [outsideMean_eq, sum_eq_card_mul_mean (J := Fin m) (by simpa using hm) f,
    hf, mul_zero, zero_sub]
  simp only [denominator, Fintype.card_fin]

theorem mean_injection_sum_sq_succ {m : ℕ} (hm : m < Fintype.card X)
    (f : X → ℝ) (hf : mean (uniformWeight X) f = 0) :
    mean (uniformWeight (Fin (m + 1) ↪ X)) (fun a => (∑ j, f (a j)) ^ 2) =
      normSq (uniformWeight X) f +
        (1 - 2 / ((Fintype.card X : ℝ) - m)) *
          mean (uniformWeight (Fin m ↪ X)) (fun a => (∑ j, f (a j)) ^ 2) := by
  let : Nonempty X := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hm)
  let : Nonempty (Fin m ↪ X) := Function.Embedding.nonempty_of_card_le (by simpa using hm.le)
  have hrem (a : Fin m ↪ X) : Nonempty (remaining a) := by
    apply Finset.Nonempty.to_subtype
    apply Finset.card_pos.mp
    rw [card_remaining, Fintype.card_fin]
    omega
  rw [mean_uniform_injection_succ]
  have hpoint (a : Fin m ↪ X) :
      mean (uniformWeight (remaining a))
        (fun x => (∑ j : Fin (m + 1), f (consEmbedding a x j)) ^ 2) =
      outsideMean (fun x => f x ^ 2) a +
        (1 - 2 / ((Fintype.card X : ℝ) - m)) * (∑ j, f (a j)) ^ 2 := by
    let := hrem a
    have he : (fun x : remaining a => (∑ j : Fin (m + 1), f (consEmbedding a x j)) ^ 2) =
        fun x => f x.val ^ 2 + 2 * f x.val * (∑ j, f (a j)) + (∑ j, f (a j)) ^ 2 := by
      funext x
      simp only [Fin.sum_univ_succ, consEmbedding_zero, consEmbedding_succ]
      ring
    rw [he, mean_add, mean_add, mean_mul_const, mean_const_mul,
      mean_const isProbabilityWeight_uniformWeight,
      ← outsideMean_eq_mean_remaining (by simpa using hm) f a,
      ← outsideMean_eq_mean_remaining (by simpa using hm) (fun x => f x ^ 2) a,
      outsideMean_eq_neg_sum hm f hf]
    ring
  simp_rw [hpoint]
  rw [mean_add, mean_const_mul, mean_outsideMean (by simpa using hm)]
  rfl

/-- Exact finite-population variance for every centered real function. -/
theorem mean_injection_sum_sq {m : ℕ} (hn : 2 ≤ Fintype.card X)
    (hm : m ≤ Fintype.card X) (f : X → ℝ) (hf : mean (uniformWeight X) f = 0) :
    mean (uniformWeight (Fin m ↪ X)) (fun a => (∑ j, f (a j)) ^ 2) =
      (m : ℝ) * ((Fintype.card X : ℝ) - m) / ((Fintype.card X : ℝ) - 1) *
        normSq (uniformWeight X) f := by
  induction m with
  | zero => simp [mean]
  | succ m ih =>
    have hmn : m < Fintype.card X := by omega
    rw [mean_injection_sum_sq_succ hmn f hf, ih (by omega)]
    have hd : (Fintype.card X : ℝ) - m ≠ 0 :=
      ne_of_gt (sub_pos.mpr (by exact_mod_cast hmn))
    have hd1 : (Fintype.card X : ℝ) - 1 ≠ 0 :=
      ne_of_gt (sub_pos.mpr (by exact_mod_cast (show 1 < Fintype.card X by omega)))
    push_cast
    field_simp; ring

theorem normSq_outsideMean_eq {m : ℕ} (hm : m < Fintype.card X)
    (f : X → ℝ) (hf : mean (uniformWeight X) f = 0) :
    normSq (uniformWeight (Fin m ↪ X)) (outsideMean f) =
      exactError m (Fintype.card X) ^ 2 * normSq (uniformWeight X) f := by
  by_cases hm0 : m = 0
  · subst m
    have he : outsideMean (J := Fin 0) f = fun _ => 0 := by
      funext a
      simp [outsideMean_eq_neg_sum hm f hf a]
    simp [he, normSq]
  · have hn : 2 ≤ Fintype.card X := by omega
    have hd : (Fintype.card X : ℝ) - m ≠ 0 :=
      ne_of_gt (sub_pos.mpr (by exact_mod_cast hm))
    have he : (fun a : Fin m ↪ X => outsideMean f a ^ 2) =
        fun a => (∑ j, f (a j)) ^ 2 * (((Fintype.card X : ℝ) - m) ^ 2)⁻¹ := by
      funext a
      rw [outsideMean_eq_neg_sum hm f hf a]
      rw [div_pow, neg_sq]
      rfl
    change mean _ (fun a => outsideMean f a ^ 2) = _
    rw [he, mean_mul_const, mean_injection_sum_sq hn hm.le f hf, exactError_sq hm]
    field_simp

theorem exact_meanZeroBound {m : ℕ} (hm : m < Fintype.card X) :
    WeightedChannel.MeanZeroBound (uniformWeight X) (uniformWeight (Fin m ↪ X)) kernel
      (exactError m (Fintype.card X)) := by
  intro f hf
  have he : WeightedChannel.apply (uniformWeight X) (kernel (J := Fin m)) f = outsideMean f := by
    funext a
    exact apply_eq_outsideMean (by simpa using hm) f a
  rw [he, normSq_outsideMean_eq hm f hf]

theorem exact_meanZeroBound_pi {ι : Type v} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {m : ℕ} {ε : ℝ}
    (hm : ∀ i, m < Fintype.card (V i))
    (he : ∀ i, exactError m (Fintype.card (V i)) ≤ ε) :
    WeightedChannel.MeanZeroBound
      (piWeight (fun i => uniformWeight (V i)))
      (piWeight (fun i => uniformWeight (Fin m ↪ V i)))
      (WeightedChannel.piKernel (fun i => kernel (J := Fin m) (X := V i))) ε := by
  let instV (i : ι) : Nonempty (V i) :=
    Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hm i))
  let instA (i : ι) : Nonempty (Fin m ↪ V i) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (hm i).le)
  exact WeightedChannel.meanZeroBound_pi
    (fun _ => isProbabilityWeight_uniformWeight)
    (fun _ => isProbabilityWeight_uniformWeight)
    (fun i => stationary (by simpa using hm i)) (fun i => kernel_nonneg (by simpa using hm i))
    (fun i => (exact_meanZeroBound (hm i)).mono isProbabilityWeight_uniformWeight.1
      (exactError_nonneg _ _) (he i))

end SingletonTransfer.InjectionChannel
