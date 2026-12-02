module

public import SingletonTransfer.Palette.AverageCoordinateDegree

/-!
# Numerical parameters for the weighted shadow selector

The record lists only scalar inequalities. The selector constructs all
kernels, samples, sections, labels, and homomorphisms from these numbers.
An explicit constructor is supplied separately, so no regularity or
combinatorial existence assertion is hidden in this interface.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

def shadowSelectorThreshold (q : ℕ) : ℝ := 1 - 3 / q + 3 / (q : ℝ) ^ 2

def shadowSelectorNorm (q : ℕ) : ℝ := 64 / q

def shadowSelectorMissing (q : ℕ) : ℝ := 3 / (2 * q)

def shadowSelectorStarBound (q : ℕ) (η : ℝ) : ℝ :=
  12 * η * q * shadowSelectorNorm q +
    q * (shadowSelectorNorm q ^ 2 / (η / 6)) +
      (shadowSelectorMissing q / (η / (2 * q))) * shadowSelectorNorm q

structure ShadowSelectorParameters (q h : ℕ) where
  length : ℕ
  eta : ℝ
  anchor : ℝ
  q_large : 2 ≤ q
  length_three : 3 ≤ length
  length_large : h ≤ length
  eta_pos : 0 < eta
  anchor_pos : 0 < anchor
  kernel_small : 6 * (3 / (q : ℝ)) ≤ 1 / 3
  clique_small : (6 : ℝ) * length * (length.choose 3) * (3 / q) < 1
  data_small : ((h : ℝ) - 1) / length ≤ eta
  shadow_small : shadowSelectorMissing q ≤ 1
  shadow_square : (1 - shadowSelectorMissing q) ^ 2 ≤ shadowSelectorThreshold q
  heavy_cut : 24 * shadowSelectorNorm q ^ 2 ≤ eta / q
  anchor_size : ∀ a : ℝ, eta / q < a →
    anchor ≤ (1 / 4 : ℝ) * (a / shadowSelectorNorm q) ^ (3 / 2 : ℝ)
  leak_small : (q : ℝ) * (shadowSelectorNorm q ^ 2 / anchor +
    shadowSelectorMissing q * shadowSelectorNorm q) ≤ eta
  coverage_small : 3 * eta < (2 : ℝ) ^ (-18 : ℝ)
  high_cut : eta / (2 * q) ≤ eta / q - shadowSelectorNorm q ^ 2 / anchor -
    shadowSelectorMissing q * (eta / 6)
  star_small : (h : ℝ) * shadowSelectorStarBound q eta < 1

end SingletonTransfer.Palette
