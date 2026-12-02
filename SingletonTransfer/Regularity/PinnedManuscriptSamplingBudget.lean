module

public import SingletonTransfer.Regularity.PinnedPaletteNumerics
public import SingletonTransfer.Density.SamplingPrefixParameters

/-!
# The manuscript sample-size conditions imply the pinned sampling budget

A larger deviation allowance uses the available density margin. Squaring
the manuscript tail bound absorbs the repeated neighborhood events in the
existing sampler, so no additional lower bound on the sample order is used.
-/

@[expose] public section

namespace SingletonTransfer.Regularity

theorem pinned_manuscript_loss_bounds {d g : ℝ} (hd : 0 ≤ d) (hg : 0 < g)
    (hdg : d + g ≤ 1) :
    0 < g / 64 ∧ g / 64 < 1 / 2 ∧
      0 ≤ d + 7 * g / 16 ∧ d + 7 * g / 16 ≤ 1 ∧
      0 < 3 * g / 8 ∧ 3 * g / 8 ≤ 1 ∧
      d + 7 * g / 16 + g / 64 ≤ d + g / 2 ∧
      g / 64 ≤ d + g := by
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> linarith

theorem pinned_manuscript_density_margin {d g x : ℝ} (hd : 0 ≤ d) (hg : 0 < g)
    (hdg : d + g ≤ 1) (hx : x ≤ g / 64) :
    d + 7 * g / 16 ≤ d + g - g / 64 - g / 64 - x - g / 64 - g / 64 -
      (1 + g / 64) * (g / 64) := by
  have hsq : (g / 64) ^ 2 ≤ g / 64 := by nlinarith
  nlinarith only [hg, hx, hsq]

theorem pinned_manuscript_sampling_budget (s S n : ℕ) (hs : 2 ≤ s)
    {g : ℝ} (hg : 0 < g)
    (hn : 16 * (s : ℝ) / g ≤ n)
    (htail : ((n : ℝ) ^ s + S + 1) *
      Real.exp (-(g ^ 2 * ((n : ℝ) - s)) / 32) < 1 / 16) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 0 < m ∧
      4 * ((s : ℝ) + 1) / (3 * g / 8) ≤ n ∧
      (n : ℝ) ^ 2 / m + ((S : ℝ) + 1) * (n : ℝ) ^ s *
        (δ + Real.exp (-(3 * g / 8) ^ 2 * (n : ℝ) / 2)) < 1 := by
  have hn₀ : 16 * (s : ℝ) ≤ (n : ℝ) * g := (div_le_iff₀ hg).mp hn
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hsize : 4 * ((s : ℝ) + 1) / (3 * g / 8) ≤ n := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * g / 8)).mpr
    nlinarith only [hn₀, hsR]
  let x : ℝ := -(g ^ 2 * ((n : ℝ) - s)) / 32
  let z : ℝ := (n : ℝ) ^ s + S + 1
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hnPow : 0 ≤ (n : ℝ) ^ s := by positivity
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hcoefficient : ((S : ℝ) + 1) * (n : ℝ) ^ s ≤ z ^ 2 := by
    dsimp [z]
    nlinarith [sq_nonneg ((n : ℝ) ^ s), sq_nonneg ((S : ℝ) + 1)]
  have hexponent : -(3 * g / 8) ^ 2 * (n : ℝ) / 2 ≤ x + x := by
    dsimp [x]
    nlinarith [mul_nonneg (sq_nonneg g) (Nat.cast_nonneg n),
      mul_nonneg (sq_nonneg g) (Nat.cast_nonneg s)]
  have hexp : Real.exp (-(3 * g / 8) ^ 2 * (n : ℝ) / 2) ≤ (Real.exp x) ^ 2 := by
    calc
      _ ≤ Real.exp (x + x) := Real.exp_le_exp.mpr hexponent
      _ = (Real.exp x) ^ 2 := by rw [Real.exp_add, pow_two]
  have htail₀ : z * Real.exp x < 1 / 16 := htail
  have htailpos : 0 ≤ z * Real.exp x := mul_nonneg hz (Real.exp_pos _).le
  have htailsq : (z * Real.exp x) ^ 2 < 1 / 256 := by nlinarith
  have htail' : ((S : ℝ) + 1) * (n : ℝ) ^ s *
      Real.exp (-(3 * g / 8) ^ 2 * (n : ℝ) / 2) < 1 / 8 := by
    calc
      _ ≤ z ^ 2 * (Real.exp x) ^ 2 :=
        mul_le_mul hcoefficient hexp (Real.exp_pos _).le (sq_nonneg _)
      _ = (z * Real.exp x) ^ 2 := (mul_pow _ _ _).symm
      _ < 1 / 8 := htailsq.trans (by norm_num)
  let K : ℕ := (S + 1) * n ^ s
  have hK : (K : ℝ) = ((S : ℝ) + 1) * (n : ℝ) ^ s := by
    simp only [K, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  let δ : ℝ := 1 / (8 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : (K : ℝ) * δ < 1 / 8 := by
    dsimp [δ]
    rw [← mul_div_assoc, mul_one]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * ((K : ℝ) + 1))).mpr
    linarith
  refine ⟨δ, hδ, 8 * n ^ 2 + 1, ?_⟩
  intro m hm
  have hmpos : 0 < m := by omega
  have hmR : 8 * (n : ℝ) ^ 2 + 1 ≤ m := by exact_mod_cast hm
  have hcollision : (n : ℝ) ^ 2 / m < 1 / 8 := by
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hmpos)).mpr
    linarith only [hmR]
  refine ⟨hmpos, hsize, ?_⟩
  rw [← hK] at htail' ⊢
  rw [mul_add]
  linarith only [hcollision, hsmall, htail']

end SingletonTransfer.Regularity
