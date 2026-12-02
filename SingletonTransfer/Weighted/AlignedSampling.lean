module

public import SingletonTransfer.Weighted.Sections

/-!
# Aligned positions in independent finite tuple samples

Each coordinate is sampled from its own tuple distribution. Exact one-position
marginals give the product marginal at every aligned position, including when
the coordinate family is empty. The counting bounds below use the actual
finite product distribution.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w

section FiniteMeans

variable {A : Type u} {B : Type v} [Fintype A] [Fintype B]

theorem mean_pushWeight (f : A → B) (μ : A → ℝ) (g : B → ℝ) :
    mean (Palette.pushWeight f μ) g = mean μ (g ∘ f) := by
  classical
  simp only [mean, Palette.pushWeight, Finset.sum_filter,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [eq_comm]

/-- A strict upper bound on an expectation is witnessed at a point of positive
weight. Zero-weight points cannot supply the witness. -/
theorem exists_pos_weight_of_mean_lt {μ : A → ℝ} {g : A → ℝ} {c : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hmean : mean μ g < c) :
    ∃ x, 0 < μ x ∧ g x < c := by
  by_contra h
  push Not at h
  have hle : mean μ (fun _ => c) ≤ mean μ g := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : μ x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left
        (h x (lt_of_le_of_ne (hμ.1 x) (Ne.symm hx))) (hμ.1 x)
  rw [mean_const hμ] at hle
  exact (not_lt_of_ge hle) hmean

end FiniteMeans

variable {ι : Type u} {X : ι → Type v} {n : ℕ}

/-- The point obtained by reading one common position in all sampled tuples. -/
def alignedPoint (ξ : ∀ i, Fin n → X i) (a : Fin n) : ∀ i, X i :=
  fun i => ξ i a

/-- Positions whose aligned points lie in a given set. -/
noncomputable def alignedPositions (D : Finset (∀ i, X i))
    (ξ : ∀ i, Fin n → X i) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun a => alignedPoint ξ a ∈ D)

@[simp] theorem mem_alignedPositions {D : Finset (∀ i, X i)}
    {ξ : ∀ i, Fin n → X i} {a : Fin n} :
    a ∈ alignedPositions D ξ ↔ alignedPoint ξ a ∈ D := by
  classical
  simp [alignedPositions]

theorem card_alignedPositions_eq_sum_indicator (D : Finset (∀ i, X i))
    (ξ : ∀ i, Fin n → X i) :
    ((alignedPositions D ξ).card : ℝ) = ∑ a, indicator D (alignedPoint ξ a) := by
  classical
  simp only [alignedPositions, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, indicator]

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The exact joint marginal follows by factoring a finite product sum. -/
theorem aligned_marginal {ν : ∀ i, (Fin n → X i) → ℝ} {μ : ∀ i, X i → ℝ}
    (hmarg : ∀ i a x, (∑ t, if t a = x then ν i t else 0) = μ i x)
    (a : Fin n) (x : ∀ i, X i) :
    (∑ ξ, if alignedPoint ξ a = x then piWeight ν ξ else 0) = piWeight μ x := by
  classical
  calc
    (∑ ξ, if alignedPoint ξ a = x then piWeight ν ξ else 0) =
        ∑ ξ : ∀ i, Fin n → X i, ∏ i, if ξ i a = x i then ν i (ξ i) else 0 := by
      apply Finset.sum_congr rfl
      intro ξ _
      simp only [Fintype.prod_ite_zero, piWeight, alignedPoint, funext_iff]
    _ = ∏ i, ∑ t, if t a = x i then ν i t else 0 :=
      (Fintype.prod_sum (fun i t => if t a = x i then ν i t else 0)).symm
    _ = piWeight μ x := by simp only [hmarg, piWeight]

theorem pushWeight_alignedPoint {ν : ∀ i, (Fin n → X i) → ℝ}
    {μ : ∀ i, X i → ℝ}
    (hmarg : ∀ i a x, (∑ t, if t a = x then ν i t else 0) = μ i x)
    (a : Fin n) :
    Palette.pushWeight (fun ξ => alignedPoint ξ a) (piWeight ν) = piWeight μ := by
  classical
  funext x
  simpa only [Palette.pushWeight, Finset.sum_filter] using aligned_marginal hmarg a x

theorem mean_alignedPoint {ν : ∀ i, (Fin n → X i) → ℝ}
    {μ : ∀ i, X i → ℝ}
    (hmarg : ∀ i a x, (∑ t, if t a = x then ν i t else 0) = μ i x)
    (a : Fin n) (g : (∀ i, X i) → ℝ) :
    mean (piWeight ν) (fun ξ => g (alignedPoint ξ a)) = mean (piWeight μ) g := by
  rw [← pushWeight_alignedPoint hmarg a]
  exact (mean_pushWeight (fun ξ => alignedPoint ξ a) (piWeight ν) g).symm

/-- Expected number of aligned visits to a finite set. -/
theorem mean_card_alignedPositions {ν : ∀ i, (Fin n → X i) → ℝ}
    {μ : ∀ i, X i → ℝ}
    (hmarg : ∀ i a x, (∑ t, if t a = x then ν i t else 0) = μ i x)
    (D : Finset (∀ i, X i)) :
    mean (piWeight ν) (fun ξ => ((alignedPositions D ξ).card : ℝ)) =
      (n : ℝ) * mass (piWeight μ) D := by
  simp only [card_alignedPositions_eq_sum_indicator]
  rw [mean_sum]
  simp only [mean_alignedPoint hmarg, mean_indicator, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A count bound on every supported draw gives a bound on product mass. -/
theorem aligned_mass_mul_le_of_count_le {ν : ∀ i, (Fin n → X i) → ℝ}
    {μ : ∀ i, X i → ℝ} (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (hmarg : ∀ i a x, (∑ t, if t a = x then ν i t else 0) = μ i x)
    (D : Finset (∀ i, X i)) (c : ℝ)
    (hcount : ∀ ξ, piWeight ν ξ ≠ 0 → ((alignedPositions D ξ).card : ℝ) ≤ c) :
    (n : ℝ) * mass (piWeight μ) D ≤ c := by
  classical
  have hprob := isProbabilityWeight_pi hν
  rw [← mean_card_alignedPositions hmarg D, ← mean_const hprob c]
  apply Finset.sum_le_sum
  intro ξ _
  by_cases hξ : piWeight ν ξ = 0
  · simp [hξ]
  · exact mul_le_mul_of_nonneg_left (hcount ξ hξ) (hprob.1 ξ)

theorem aligned_mass_le_of_count_le {ν : ∀ i, (Fin n → X i) → ℝ}
    {μ : ∀ i, X i → ℝ} (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (hmarg : ∀ i a x, (∑ t, if t a = x then ν i t else 0) = μ i x)
    (hn : 0 < n) (D : Finset (∀ i, X i)) (c : ℝ)
    (hcount : ∀ ξ, piWeight ν ξ ≠ 0 → ((alignedPositions D ξ).card : ℝ) ≤ c) :
    mass (piWeight μ) D ≤ c / (n : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).2
  simpa only [mul_comm] using aligned_mass_mul_le_of_count_le hν hmarg D c hcount

end SingletonTransfer.WeightedKernel
