module

public import SingletonTransfer.Reduced.SamplingProducts

/-! # Uniform finite sampling under equivalences and constant-size fibers -/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators
open Reduced.Sampling

universe u v

theorem mean_uniform_equiv {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : B → ℝ) :
    mean (uniformWeight A) (fun a => f (e a)) = mean (uniformWeight B) f := by
  rw [← average_eq_mean, ← average_eq_mean]
  exact average_equiv e f

theorem uniformWeight_sigma_of_card {A : Type u} {B : A → Type v}
    [Fintype A] [∀ a, Fintype (B a)] {n : ℕ} (hc : ∀ a, Fintype.card (B a) = n)
    (p : Σ a, B a) :
    uniformWeight (Σ a, B a) p = uniformWeight A p.1 * uniformWeight (B p.1) p.2 := by
  have hcard : Fintype.card (Σ a, B a) = Fintype.card A * n := by
    simp [Fintype.card_sigma, hc]
  simp only [uniformWeight, hcard, hc, Nat.cast_mul, one_div_mul_one_div]

theorem mean_uniform_sigma_of_card {A : Type u} {B : A → Type v}
    [Fintype A] [∀ a, Fintype (B a)] {n : ℕ} (hc : ∀ a, Fintype.card (B a) = n)
    (f : (Σ a, B a) → ℝ) :
    mean (uniformWeight (Σ a, B a)) f =
      mean (uniformWeight A) (fun a => mean (uniformWeight (B a)) (fun b => f ⟨a, b⟩)) := by
  simp only [mean, Fintype.sum_sigma, uniformWeight_sigma_of_card hc, Finset.mul_sum, mul_assoc]

end SingletonTransfer.WeightedKernel
