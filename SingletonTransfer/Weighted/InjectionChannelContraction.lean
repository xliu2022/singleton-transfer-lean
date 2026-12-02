module

public import SingletonTransfer.Weighted.InjectionChannel
public import SingletonTransfer.Weighted.RectangularPiKernel
public import SingletonTransfer.Weighted.BoxMean

/-!
# A sufficient dimension-free bound for punctured injection averages

Cauchy--Schwarz and the exact one-position marginal give the bound
`m / (n - m)`. For `n ≥ 2m` this is at most `2m/n`, which is already below
the error used in the selector's parameter schedule. The estimate therefore
avoids any assumed sampling variance or spectral formula.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedChannel

open WeightedKernel

theorem MeanZeroBound.mono {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ} {ρ ε : ℝ}
    (h : MeanZeroBound μ ν K ρ) (hμ : ∀ x, 0 ≤ μ x)
    (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε) : MeanZeroBound μ ν K ε := by
  intro f hf
  exact (h f hf).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hρ hρε 2) (normSq_nonneg hμ f))

end SingletonTransfer.WeightedChannel

namespace SingletonTransfer.InjectionChannel

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w

variable {J : Type u} {X : Type v} [Fintype J] [Fintype X] [DecidableEq X]

def error (J : Type u) (X : Type v) [Fintype J] [Fintype X] : ℝ :=
  Fintype.card J / denominator J X

omit [DecidableEq X] in
theorem error_nonneg (hm : Fintype.card J < Fintype.card X) : 0 ≤ error J X :=
  div_nonneg (Nat.cast_nonneg _) (denominator_pos hm).le

theorem outsideMean_centered_point_bound (hm : Fintype.card J < Fintype.card X)
    (f : X → ℝ) (hf : mean (uniformWeight X) f = 0) (a : J ↪ X) :
    (outsideMean f a) ^ 2 ≤
      (Fintype.card J : ℝ) / (denominator J X) ^ 2 * ∑ j, (f (a j)) ^ 2 := by
  have hsum : (∑ x, f x) = 0 := by rw [sum_eq_card_mul_mean hm f, hf, mul_zero]
  have hs : (∑ j, f (a j)) ^ 2 ≤ (Fintype.card J : ℝ) * ∑ j, (f (a j)) ^ 2 := by
    simpa using weighted_sum_sq_le (fun _ : J => (show (0 : ℝ) ≤ 1 by norm_num))
      (fun j => f (a j))
  calc
    (outsideMean f a) ^ 2 = (∑ j, f (a j)) ^ 2 / (denominator J X) ^ 2 := by
      rw [outsideMean_eq, hsum, zero_sub, div_pow, neg_sq]
    _ ≤ ((Fintype.card J : ℝ) * ∑ j, (f (a j)) ^ 2) / (denominator J X) ^ 2 :=
      div_le_div_of_nonneg_right hs (sq_nonneg _)
    _ = _ := by ring

theorem meanZeroBound (hm : Fintype.card J < Fintype.card X) :
    WeightedChannel.MeanZeroBound (uniformWeight X) (uniformWeight (J ↪ X)) kernel
      (error J X) := by
  let : Nonempty (J ↪ X) := Function.Embedding.nonempty_of_card_le hm.le
  intro f hf
  have happ : WeightedChannel.apply (uniformWeight X) (kernel (J := J)) f =
      outsideMean (J := J) f := by
    funext a
    exact apply_eq_outsideMean hm f a
  rw [happ]
  calc
    normSq (uniformWeight (J ↪ X)) (outsideMean f) ≤
        mean (uniformWeight (J ↪ X)) (fun a =>
          (Fintype.card J : ℝ) / (denominator J X) ^ 2 * ∑ j, (f (a j)) ^ 2) :=
      mean_mono isProbabilityWeight_uniformWeight.1 (outsideMean_centered_point_bound hm f hf)
    _ = (Fintype.card J : ℝ) / (denominator J X) ^ 2 *
        ((Fintype.card J : ℝ) * normSq (uniformWeight X) f) := by
      rw [mean_const_mul, mean_sum]
      have he (j : J) : mean (uniformWeight (J ↪ X)) (fun a => (f (a j)) ^ 2) =
          normSq (uniformWeight X) f := normSq_injection_evaluation j f
      simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (error J X) ^ 2 * normSq (uniformWeight X) f := by
      unfold error
      ring

omit [DecidableEq X] in
theorem error_le_two_card_div (hm : Fintype.card J < Fintype.card X)
    (hlarge : 2 * Fintype.card J ≤ Fintype.card X) :
    error J X ≤ 2 * Fintype.card J / (Fintype.card X : ℝ) := by
  have hden := denominator_pos (J := J) (X := X) hm
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Nat.zero_lt_of_lt hm
  have hlarge' : (2 : ℝ) * Fintype.card J ≤ Fintype.card X := by exact_mod_cast hlarge
  unfold error
  apply (div_le_div_iff₀ hden hn).2
  unfold denominator
  nlinarith [Nat.cast_nonneg (Fintype.card J) (α := ℝ)]

section Products

variable {ι : Type w} {A : ι → Type u} {V : ι → Type v}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)]

/-- The actual outside-injection channel has the same common bound in every
finite dependent product, irrespective of the number of coordinates. -/
theorem meanZeroBound_pi {ε : ℝ}
    (hm : ∀ i, Fintype.card (A i) < Fintype.card (V i))
    (he : ∀ i, error (A i) (V i) ≤ ε) :
    WeightedChannel.MeanZeroBound
      (piWeight (fun i => uniformWeight (V i)))
      (piWeight (fun i => uniformWeight (A i ↪ V i)))
      (WeightedChannel.piKernel (fun i => kernel (J := A i) (X := V i))) ε := by
  let instV (i : ι) : Nonempty (V i) :=
    Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hm i))
  let instA (i : ι) : Nonempty (A i ↪ V i) :=
    Function.Embedding.nonempty_of_card_le (hm i).le
  exact WeightedChannel.meanZeroBound_pi
    (fun _ => isProbabilityWeight_uniformWeight)
    (fun _ => isProbabilityWeight_uniformWeight)
    (fun i => stationary (hm i)) (fun i => kernel_nonneg (hm i))
    (fun i => (meanZeroBound (hm i)).mono isProbabilityWeight_uniformWeight.1
      (error_nonneg (hm i)) (he i))

end Products

end SingletonTransfer.InjectionChannel
