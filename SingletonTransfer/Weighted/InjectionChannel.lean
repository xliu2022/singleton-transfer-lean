module

public import SingletonTransfer.Weighted.UniformInjectionSampling
public import SingletonTransfer.Weighted.RectangularKernel

/-!
# The actual channel that averages outside a uniformly sampled injection

The output space is the type of ordered injections, and the remaining
vertices are the actual complement of their image. The two marginal
identities are proved directly from the uniform injection marginals.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.InjectionChannel

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

variable {J : Type u} {X : Type v} [Fintype J] [Fintype X] [DecidableEq X]

def used (a : J ↪ X) : Finset X := Finset.univ.image a

def remaining (a : J ↪ X) : Finset X := Finset.univ \ used a

def denominator (J : Type u) (X : Type v) [Fintype J] [Fintype X] : ℝ :=
  Fintype.card X - Fintype.card J

def kernel (a : J ↪ X) (x : X) : ℝ :=
  if x ∈ remaining a then (Fintype.card X : ℝ) / denominator J X else 0

def outsideMean (f : X → ℝ) (a : J ↪ X) : ℝ :=
  (∑ x ∈ remaining a, f x) / denominator J X

omit [Fintype X] in
@[simp] theorem card_used (a : J ↪ X) : (used a).card = Fintype.card J := by
  rw [used, Finset.card_image_of_injective _ a.injective, Finset.card_univ]

@[simp] theorem card_remaining (a : J ↪ X) :
    (remaining a).card = Fintype.card X - Fintype.card J := by
  rw [remaining, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    card_used]

omit [Fintype X] in
theorem sum_used (a : J ↪ X) (f : X → ℝ) :
    (∑ x ∈ used a, f x) = ∑ j, f (a j) := by
  rw [used, Finset.sum_image]
  intro j _ l _ h
  exact a.injective h

theorem sum_remaining (a : J ↪ X) (f : X → ℝ) :
    (∑ x ∈ remaining a, f x) = (∑ x, f x) - ∑ j, f (a j) := by
  have h := Finset.sum_sdiff (Finset.subset_univ (used a)) (f := f)
  rw [sum_used] at h
  change (∑ x ∈ remaining a, f x) + (∑ j, f (a j)) = ∑ x, f x at h
  linarith

omit [DecidableEq X] in
theorem denominator_pos (hm : Fintype.card J < Fintype.card X) :
    0 < denominator J X := by
  unfold denominator
  exact sub_pos.mpr (by exact_mod_cast hm)

theorem kernel_nonneg (hm : Fintype.card J < Fintype.card X) (a : J ↪ X) (x : X) :
    0 ≤ kernel a x := by
  unfold kernel
  split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (denominator_pos hm).le
  · exact le_rfl

theorem apply_eq_outsideMean (hm : Fintype.card J < Fintype.card X)
    (f : X → ℝ) (a : J ↪ X) :
    WeightedChannel.apply (uniformWeight X) kernel f a = outsideMean f a := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [WeightedChannel.apply, uniformWeight, kernel, outsideMean, Finset.sum_div]
  calc
    _ = ∑ x, if x ∈ remaining a then f x / denominator J X else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ remaining a
      · simp only [hx, ite_true]
        field_simp
      · simp only [hx, ite_false, mul_zero, zero_mul]
    _ = _ := by simp [Finset.sum_ite_mem]

theorem outsideMean_eq (f : X → ℝ) (a : J ↪ X) :
    outsideMean f a = ((∑ x, f x) - ∑ j, f (a j)) / denominator J X := by
  rw [outsideMean, sum_remaining]

omit [DecidableEq X] in
theorem sum_eq_card_mul_mean (hm : Fintype.card J < Fintype.card X) (f : X → ℝ) :
    (∑ x, f x) = (Fintype.card X : ℝ) * mean (uniformWeight X) f := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [mean, uniformWeight, ← Finset.mul_sum]
  field_simp

theorem mean_outsideMean (hm : Fintype.card J < Fintype.card X) (f : X → ℝ) :
    mean (uniformWeight (J ↪ X)) (outsideMean f) = mean (uniformWeight X) f := by
  let : Nonempty (J ↪ X) := Function.Embedding.nonempty_of_card_le hm.le
  have hden := denominator_pos (J := J) (X := X) hm
  have he : outsideMean (J := J) f = fun a : J ↪ X =>
      ((∑ x, f x) - ∑ j, f (a j)) * (denominator J X)⁻¹ := by
    funext a
    rw [outsideMean_eq, div_eq_mul_inv]
  rw [he, mean_mul_const, mean_sub, mean_const isProbabilityWeight_uniformWeight,
    mean_sum]
  simp_rw [mean_injection_evaluation]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sum_eq_card_mul_mean hm f]
  unfold denominator at hden ⊢
  field_simp

theorem stationary (hm : Fintype.card J < Fintype.card X) :
    WeightedChannel.Stationary (uniformWeight X) (uniformWeight (J ↪ X)) kernel := by
  classical
  constructor
  · intro a
    have hcard : ((remaining a).card : ℝ) = denominator J X := by
      rw [card_remaining, Nat.cast_sub hm.le]
      rfl
    have h := apply_eq_outsideMean hm (fun _ => 1) a
    simpa only [WeightedChannel.apply, mul_one, WeightedChannel.rowMass, outsideMean,
      Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
      div_self (ne_of_gt (denominator_pos (J := J) (X := X) hm))] using h
  · intro x
    let f : X → ℝ := fun z => if z = x then 1 else 0
    have h := mean_outsideMean hm f
    have happly : outsideMean (J := J) f = fun a : J ↪ X => uniformWeight X x * kernel a x := by
      funext a
      rw [← apply_eq_outsideMean hm f a]
      simp [WeightedChannel.apply, f]
    rw [happly, mean_const_mul] at h
    have hright : mean (uniformWeight X) f = uniformWeight X x := by simp [mean, f]
    rw [hright] at h
    have hp : 0 < uniformWeight X x := by
      unfold uniformWeight
      exact one_div_pos.mpr (by exact_mod_cast Nat.zero_lt_of_lt hm)
    have he : mean (uniformWeight (J ↪ X)) (fun a => kernel a x) = 1 := by
      nlinarith
    exact he

end SingletonTransfer.InjectionChannel
