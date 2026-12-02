module

public import SingletonTransfer.Weighted.Kernel

/-!
# Independent and cross-independent sets for a finite weighted kernel

Centering the two indicator functions gives the covariance identity. The
mean-zero operator bound and weighted Cauchy--Schwarz then give the manuscript's
single-kernel measure bounds. Tensor-product preservation is a separate step.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u
variable {X : Type u} [Fintype X]

def inner (μ f g : X → ℝ) : ℝ := ∑ x, μ x * f x * g x

def mass (μ : X → ℝ) (S : Finset X) : ℝ := ∑ x ∈ S, μ x

noncomputable def indicator (S : Finset X) (x : X) : ℝ := by
  classical
  exact if x ∈ S then 1 else 0

noncomputable def centeredIndicator (μ : X → ℝ) (S : Finset X) (x : X) : ℝ :=
  indicator S x - mass μ S

omit [Fintype X] in
theorem mass_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (S : Finset X) :
    0 ≤ mass μ S := Finset.sum_nonneg fun x _ => hμ x

theorem mass_le_one {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ) (S : Finset X) :
    mass μ S ≤ 1 := by
  rw [← hμ.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun x _ _ => hμ.1 x)

theorem mean_indicator (μ : X → ℝ) (S : Finset X) :
    mean μ (indicator S) = mass μ S := by
  classical
  simp [mean, indicator, mass, Finset.sum_ite_mem]

omit [Fintype X] in
theorem indicator_sq (S : Finset X) (x : X) : (indicator S x) ^ 2 = indicator S x := by
  classical
  by_cases h : x ∈ S <;> simp [indicator, h]

theorem mean_centeredIndicator {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (S : Finset X) : mean μ (centeredIndicator μ S) = 0 := by
  simp only [mean, centeredIndicator, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change mean μ (indicator S) - (∑ x, μ x) * mass μ S = 0
  rw [mean_indicator, hμ.2]
  ring

theorem normSq_centeredIndicator {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (S : Finset X) : normSq μ (centeredIndicator μ S) = mass μ S * (1 - mass μ S) := by
  have hpoint (x : X) : μ x * (centeredIndicator μ S x) ^ 2 =
      μ x * indicator S x - 2 * mass μ S * (μ x * indicator S x) +
        mass μ S ^ 2 * μ x := by
    dsimp [centeredIndicator]
    have hs := congrArg (fun a : ℝ => μ x * a) (indicator_sq S x)
    nlinarith only [hs]
  simp only [normSq, hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  change mean μ (indicator S) - 2 * mass μ S * mean μ (indicator S) +
    mass μ S ^ 2 * (∑ x, μ x) = _
  rw [mean_indicator, hμ.2]
  ring

theorem inner_sq_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f g : X → ℝ) :
    inner μ f g ^ 2 ≤ normSq μ f * normSq μ g := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro x _
    exact mul_nonneg (hμ x) (sq_nonneg _)
  · intro x _
    exact mul_nonneg (hμ x) (sq_nonneg _)
  · intro x _
    nlinarith [sq_nonneg (μ x * f x * g x)]

theorem apply_sub_const {μ : X → ℝ} {K : X → X → ℝ}
    (hK : DoublyStochastic μ K) (f : X → ℝ) (b : ℝ) (x : X) :
    apply μ K (fun y => f y - b) x = apply μ K f x - b := by
  simp only [apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change apply μ K f x - rowMass μ K x * b = _
  rw [hK.1]
  unfold apply
  ring

theorem inner_sub_const {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (f g : X → ℝ) (a b : ℝ) :
    inner μ (fun x => f x - a) (fun x => g x - b) =
      inner μ f g - a * mean μ g - b * mean μ f + a * b := by
  have he (x : X) : μ x * (f x - a) * (g x - b) =
      μ x * f x * g x - a * (μ x * g x) - b * (μ x * f x) + a * b * μ x := by ring
  simp only [inner, he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hμ.2]
  simp only [mean, mul_one]

theorem inner_indicator_apply_eq_zero {μ : X → ℝ} {K : X → X → ℝ}
    (A B : Finset X) (hcross : ∀ x ∈ A, ∀ y ∈ B, K x y = 0) :
    inner μ (indicator A) (apply μ K (indicator B)) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x ∈ A
  · have he : apply μ K (indicator B) x = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : y ∈ B
      · simp [hcross x hx y hy]
      · simp [indicator, hy]
    simp [he]
  · simp [indicator, hx]

/-- Cross-independence becomes a covariance of minus the product of masses. -/
theorem inner_centered_apply_centered {μ : X → ℝ} {K : X → X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hK : DoublyStochastic μ K)
    (A B : Finset X) (hcross : ∀ x ∈ A, ∀ y ∈ B, K x y = 0) :
    inner μ (centeredIndicator μ A) (apply μ K (centeredIndicator μ B)) =
      -(mass μ A * mass μ B) := by
  have he : apply μ K (centeredIndicator μ B) =
      fun x => apply μ K (indicator B) x - mass μ B := by
    funext x
    exact apply_sub_const hK _ _ x
  rw [he]
  change inner μ (fun x => indicator A x - mass μ A)
    (fun x => apply μ K (indicator B) x - mass μ B) = _
  rw [inner_sub_const hμ, inner_indicator_apply_eq_zero A B hcross,
    hK.mean_apply, mean_indicator, mean_indicator]
  ring

/-- The squared mixing estimate for two cross-independent sets. -/
theorem cross_mass_sq_le {μ : X → ℝ} {K : X → X → ℝ} {ρ : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hK : DoublyStochastic μ K)
    (hρ : MeanZeroBound μ K ρ) (A B : Finset X)
    (hcross : ∀ x ∈ A, ∀ y ∈ B, K x y = 0) :
    (mass μ A * mass μ B) ^ 2 ≤
      ρ ^ 2 * (mass μ A * (1 - mass μ A)) * (mass μ B * (1 - mass μ B)) := by
  have h := inner_sq_le hμ.1 (centeredIndicator μ A)
    (apply μ K (centeredIndicator μ B))
  rw [inner_centered_apply_centered hμ hK A B hcross, neg_sq] at h
  have hb := hρ (centeredIndicator μ B) (mean_centeredIndicator hμ B)
  have hm := mul_le_mul_of_nonneg_left hb (normSq_nonneg hμ.1 (centeredIndicator μ A))
  have hr := h.trans hm
  rw [normSq_centeredIndicator hμ, normSq_centeredIndicator hμ] at hr
  nlinarith only [hr]

/-- A positive-mass set can be cross-independent only from a small set. -/
theorem cross_mass_le {μ : X → ℝ} {K : X → X → ℝ} {ρ : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hK : DoublyStochastic μ K)
    (hρ : MeanZeroBound μ K ρ) (A B : Finset X)
    (hcross : ∀ x ∈ A, ∀ y ∈ B, K x y = 0) (ha : 0 < mass μ A) :
    mass μ B ≤ ρ ^ 2 / mass μ A := by
  have ha1 := mass_le_one hμ A
  have hb0 := mass_nonneg hμ.1 B
  have hb1 := mass_le_one hμ B
  by_cases hb : mass μ B = 0
  · rw [hb]
    positivity
  have hbpos : 0 < mass μ B := lt_of_le_of_ne hb0 (Ne.symm hb)
  have hab : 0 < mass μ A * mass μ B := mul_pos ha hbpos
  have hunit : (1 - mass μ A) * (1 - mass μ B) ≤ 1 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hunit
    (mul_nonneg (sq_nonneg ρ) (le_of_lt hab))
  have hs := cross_mass_sq_le hμ hK hρ A B hcross
  have hh : (mass μ A * mass μ B) * (mass μ A * mass μ B) ≤
      ρ ^ 2 * (mass μ A * mass μ B) := by nlinarith only [hm, hs]
  have ht := (mul_le_mul_iff_of_pos_right hab).mp hh
  apply (le_div_iff₀ ha).mpr
  simpa only [mul_comm] using ht

/-- The sharp independent-set bound for a kernel with mean-zero norm at most ρ. -/
theorem independent_mass_le {μ : X → ℝ} {K : X → X → ℝ} {ρ : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hK : DoublyStochastic μ K)
    (hρ : MeanZeroBound μ K ρ) (hρ0 : 0 ≤ ρ) (A : Finset X)
    (hind : ∀ x ∈ A, ∀ y ∈ A, K x y = 0) :
    mass μ A ≤ ρ / (1 + ρ) := by
  have ha0 := mass_nonneg hμ.1 A
  have ha1 := mass_le_one hμ A
  have hden : 0 < 1 + ρ := by linarith
  by_cases ha : mass μ A = 0
  · rw [ha]
    exact div_nonneg hρ0 hden.le
  have hapos : 0 < mass μ A := lt_of_le_of_ne ha0 (Ne.symm ha)
  have hs := cross_mass_sq_le hμ hK hρ A A hind
  have hp : 0 < mass μ A ^ 2 := sq_pos_of_pos hapos
  have hsq : mass μ A ^ 2 ≤ (ρ * (1 - mass μ A)) ^ 2 := by
    apply (mul_le_mul_iff_of_pos_left hp).mp
    nlinarith only [hs]
  have hroot : mass μ A ≤ ρ * (1 - mass μ A) :=
    (sq_le_sq₀ ha0 (mul_nonneg hρ0 (sub_nonneg.mpr ha1))).mp hsq
  apply (le_div_iff₀ hden).mpr
  nlinarith

end SingletonTransfer.WeightedKernel
