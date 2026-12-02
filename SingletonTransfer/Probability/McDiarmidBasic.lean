/-
Copyright (c) 2024 Kei Tsukamoto. All rights reserved.
Released under Apache 2.0 license as described in LICENSE-StatsMLlib.
Authors: Kei Tsukamoto, Kazumi Kasaura, Naoto Onda, Yuma Mizuno, Sho Sonoda

Adapted for SingletonTransfer from StatsMLlib commit
edcd3104f1eaf6b2eba9d2fc7ecb0f09aa7f606f. The expectation bound follows
Probability/Moments/Expectation.lean; Hoeffding's bound below instead uses
the already proved theorem in the project's pinned mathlib.
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral bounds used by the bounded-differences proof

The elementary expectation estimate and the exact Hoeffding exponent used
by the explicit integral martingale argument.
-/

@[expose] public section

namespace SingletonTransfer.Probability

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma abs_expectation_le_of_abs_le_const {f : Ω → ℝ} {C : ℝ}
    (h : ∀ᵐ x ∂μ, |f x| ≤ C) : |μ[f]| ≤ C := by
  have hn : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by simpa only [Real.norm_eq_abs] using h
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const hn

/-- Hoeffding's lemma in the normalization used by McDiarmid's inequality. -/
lemma hoeffding (μ : Measure Ω) [IsProbabilityMeasure μ] (t a b : ℝ)
    {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (h : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (h0 : μ[X] = 0) :
    mgf X μ t ≤ Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  have hmgf := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX h h0).mgf_le t
  convert hmgf using 1
  congr 1
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
    coe_nnnorm, Real.norm_eq_abs]
  rw [div_pow, sq_abs]
  ring

end SingletonTransfer.Probability
