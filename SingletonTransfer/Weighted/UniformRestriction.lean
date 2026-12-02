module

public import SingletonTransfer.Weighted.CoordinateCardinality

/-!
# Uniform expectations after deleting a small part of each class

Every class is replaced by an actual injected nonempty subset. An expectation
in `[0,1]` decreases by at most the sum of the removed proportions. The proof
replaces the independent coordinate laws one at a time.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators
open Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

section OneClass

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

/-- Restricting a uniform law to an injected subset costs at most the
relative number of omitted points for every function in `[0,1]`. -/
theorem mean_uniform_le_restriction (σ : Y ↪ X) (f : X → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {ρ : ℝ}
    (hloss : (Fintype.card X : ℝ) - (Fintype.card Y : ℝ) ≤
      ρ * (Fintype.card X : ℝ)) :
    mean (uniformWeight X) f ≤ mean (uniformWeight Y) (f ∘ σ) + ρ := by
  let A : Finset X := Finset.univ.map σ
  have hA : A.card = Fintype.card Y := by simp only [A, Finset.card_map, Finset.card_univ]
  have hsumA : (∑ x ∈ A, f x) = ∑ y, f (σ y) := by
    simp only [A, Finset.sum_map]
  have hrest : (∑ x ∈ Finset.univ \ A, f x) ≤
      (Fintype.card X : ℝ) - (Fintype.card Y : ℝ) := by
    have h := Finset.sum_le_sum (s := Finset.univ \ A) (fun x _ => (hf x).2)
    have hc : ((Finset.univ \ A).card : ℝ) =
        (Fintype.card X : ℝ) - (Fintype.card Y : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hA,
        Nat.cast_sub (Fintype.card_le_of_injective σ σ.injective)]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, hc] using h
  have hsum : (∑ x, f x) ≤
      (∑ y, f (σ y)) + (Fintype.card X : ℝ) - (Fintype.card Y : ℝ) := by
    have he := Finset.sum_sdiff (f := f) (Finset.subset_univ A)
    rw [hsumA] at he
    linarith only [he, hrest]
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : (Fintype.card Y : ℝ) ≤ Fintype.card X :=
    Nat.cast_le.mpr (Fintype.card_le_of_injective σ σ.injective)
  have hnonneg : 0 ≤ mean (uniformWeight Y) (f ∘ σ) := by
    rw [← average_eq_mean]
    exact average_nonneg (fun y => (hf (σ y)).1)
  have heX : (Fintype.card X : ℝ) * mean (uniformWeight X) f = ∑ x, f x := by
    rw [← average_eq_mean, average]
    exact mul_div_cancel₀ _ hX.ne'
  have heY : (Fintype.card Y : ℝ) * mean (uniformWeight Y) (f ∘ σ) =
      ∑ y, f (σ y) := by
    rw [← average_eq_mean, average]
    exact mul_div_cancel₀ _ hY.ne'
  have hm := mul_le_mul_of_nonneg_right hcard hnonneg
  apply (mul_le_mul_iff_right₀ hX).mp
  nlinarith only [hsum, heX, heY, hm, hloss]

end OneClass

section Product

variable {ι : Type u} {X : ι → Type v} {Y : ι → Type w}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]

/-- Independent restriction loses at most the sum of the actual deleted
coordinate proportions. The finite class sizes may differ arbitrarily. -/
theorem mean_pi_uniform_le_restriction (σ : ∀ i, Y i ↪ X i)
    (f : (∀ i, X i) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (ρ : ι → ℝ) (hloss : ∀ i,
      (Fintype.card (X i) : ℝ) - (Fintype.card (Y i) : ℝ) ≤
        ρ i * (Fintype.card (X i) : ℝ)) :
    mean (piWeight (fun i => uniformWeight (X i))) f ≤
      mean (piWeight (fun i => uniformWeight (Y i)))
        (fun y => f (fun i => σ i (y i))) + ∑ i, ρ i := by
  let μ (S : Finset ι) : ∀ i, X i → ℝ := fun i =>
    if i ∈ S then Palette.pushWeight (σ i) (uniformWeight (Y i)) else uniformWeight (X i)
  have hμ (S : Finset ι) (i : ι) : Palette.IsProbabilityWeight (μ S i) := by
    dsimp only [μ]
    split
    · exact isProbabilityWeight_uniformWeight.pushWeight (σ i)
    · exact isProbabilityWeight_uniformWeight
  have hind (S : Finset ι) :
      mean (piWeight (μ ∅)) f ≤ mean (piWeight (μ S)) f + ∑ i ∈ S, ρ i := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, add_zero, le_refl]
    | @insert i S hi ih =>
      have hcoord := mean_uniform_le_restriction (σ i)
        (coordinateMean (μ S) f i)
        (fun a => coordinateMean_mem_Icc (hμ S) hf i a) (hloss i)
      have hnew : μ (insert i S) = Function.update (μ S) i
          (Palette.pushWeight (σ i) (uniformWeight (Y i))) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp only [μ, Finset.mem_insert_self, ite_true, Function.update_self]
        · simp only [μ, Finset.mem_insert, hji, false_or, Function.update_of_ne hji]
      have hold : μ S i = uniformWeight (X i) := by simp only [μ, hi, ite_false]
      have hmean : mean (uniformWeight (X i)) (coordinateMean (μ S) f i) =
          mean (piWeight (μ S)) f := by
        rw [← hold, mean_coordinateMean (hμ S)]
      have hmeannew : mean (uniformWeight (Y i)) (coordinateMean (μ S) f i ∘ σ i) =
          mean (piWeight (μ (insert i S))) f := by
        rw [hnew, mean_pi_update (hμ S), mean_pushWeight]
      rw [hmean, hmeannew] at hcoord
      rw [Finset.sum_insert hi]
      linarith only [ih, hcoord]
  have h := hind Finset.univ
  have hempty : μ ∅ = fun i => uniformWeight (X i) := by
    funext i
    simp only [μ, Finset.notMem_empty, ite_false]
  have hall : μ Finset.univ = fun i => Palette.pushWeight (σ i) (uniformWeight (Y i)) := by
    funext i
    simp only [μ, Finset.mem_univ, ite_true]
  rwa [hempty, hall, ← pushWeight_pi_map, mean_pushWeight] at h

/-- The same bound holds after prescribing any surviving coordinate. -/
theorem coordinateMean_uniform_le_restriction (σ : ∀ i, Y i ↪ X i)
    (f : (∀ i, X i) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (ρ : ι → ℝ) (hloss : ∀ i,
      (Fintype.card (X i) : ℝ) - (Fintype.card (Y i) : ℝ) ≤
        ρ i * (Fintype.card (X i) : ℝ)) (i : ι) (a : Y i) :
    coordinateMean (fun j => uniformWeight (X j)) f i (σ i a) ≤
      coordinateMean (fun j => uniformWeight (Y j))
        (fun y => f (fun j => σ j (y j))) i a + ∑ j, ρ j := by
  have h := mean_pi_uniform_le_restriction σ
    (fun x => f (Function.update x i (σ i a))) (fun x => hf _) ρ hloss
  change coordinateMean (fun j => uniformWeight (X j)) f i (σ i a) ≤ _ at h
  have hfun : (fun y => f (Function.update (fun j => σ j (y j)) i (σ i a))) =
      fun y => f (fun j => σ j (Function.update y i a j)) := by
    funext y
    congr 1
    funext j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hji]
  simpa only [hfun, coordinateMean] using h

end Product
end SingletonTransfer.WeightedKernel
