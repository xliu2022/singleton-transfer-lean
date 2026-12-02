module

public import SingletonTransfer.Regularity.FiniteEnergy

/-!
# Exact resampling within finite weighted partition cells

Positive-mass cells use their actual conditional law. Unused cells use the
original probability law, so every label has a genuine law. Averaging a
resampled point over its original label preserves the original distribution.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity

open WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} [Fintype X]

/-- A zero-mass label has an arbitrary harmless ambient probability law. -/
def resampleWeight (μ : X → ℝ) (p : X → A) (a : A) (x : X) : ℝ :=
  if cellMass μ p a = 0 then μ x else
    if p x = a then μ x / cellMass μ p a else 0

theorem weight_le_cellMass {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (p : X → A) (x : X) : μ x ≤ cellMass μ p (p x) := by
  apply Finset.single_le_sum (fun y _ => hμ y)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

theorem cellMass_mul_resampleWeight {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (p : X → A) (a : A) (x : X) :
    cellMass μ p a * resampleWeight μ p a x = if p x = a then μ x else 0 := by
  by_cases ha : cellMass μ p a = 0
  · rw [ha, zero_mul]
    by_cases hx : p x = a
    · have hzero : μ x = 0 := le_antisymm (by
        simpa only [hx, ha] using weight_le_cellMass hμ p x) (hμ x)
      simp only [hx, ite_true, hzero]
    · simp only [hx, ite_false]
  · simp only [resampleWeight, ha, ite_false]
    by_cases hx : p x = a
    · rw [ite_eq_left hx, ite_eq_left hx]
      exact mul_div_cancel₀ _ ha
    · simp only [hx, ite_false, mul_zero]

theorem resampleWeight_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (p : X → A) (a : A) (x : X) : 0 ≤ resampleWeight μ p a x := by
  unfold resampleWeight
  split_ifs
  · exact hμ x
  · exact div_nonneg (hμ x) (cellMass_nonneg hμ p a)
  · exact le_rfl

theorem isProbabilityWeight_resampleWeight {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (p : X → A) (a : A) :
    Palette.IsProbabilityWeight (resampleWeight μ p a) := by
  refine ⟨resampleWeight_nonneg hμ.1 p a, ?_⟩
  by_cases ha : cellMass μ p a = 0
  · simpa only [resampleWeight, ha, ite_true] using hμ.2
  · have hsum : cellMass μ p a * (∑ x, resampleWeight μ p a x) = cellMass μ p a := by
      rw [Finset.mul_sum]
      simp only [cellMass_mul_resampleWeight hμ.1 p a]
      simp only [cellMass, Palette.pushWeight, Finset.sum_filter]
    exact (mul_left_cancel₀ ha (by simpa only [mul_one] using hsum))

variable [Fintype A]

/-- The mixture of conditional actual cell laws is the original point law. -/
theorem mean_resampleWeight {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (p : X → A) (y : X) :
    mean μ (fun x => resampleWeight μ p (p x) y) = μ y := by
  change mean μ ((fun a => resampleWeight μ p a y) ∘ p) = μ y
  rw [← mean_pushWeight p μ (fun a => resampleWeight μ p a y)]
  change (∑ a, cellMass μ p a * resampleWeight μ p a y) = μ y
  simp only [cellMass_mul_resampleWeight hμ.1 p]
  simp

/-- Resampling retains the expectation of every actual bounded or signed
function, including all zero-mass cells. -/
theorem mean_resample {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (p : X → A) (f : X → ℝ) :
    mean μ (fun x => mean (resampleWeight μ p (p x)) f) = mean μ f := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  change mean μ (fun x => resampleWeight μ p (p x) y) * f y = _
  rw [mean_resampleWeight hμ p y]

end SingletonTransfer.Regularity
