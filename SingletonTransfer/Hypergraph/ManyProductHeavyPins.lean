module

public import SingletonTransfer.Hypergraph.ProductHeavySection
public import SingletonTransfer.Weighted.PinnedSliceDeletion

/-! # Finding genuinely distinct heavy pins by deleting the previous hyperplanes -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open WeightedKernel Reduced.Sampling InjectionChannel

universe u

variable {X : Type u} [Fintype X] [DecidableEq X] {m t : ℕ} [Nonempty (Fin t)]

theorem Independent.exists_many_product_heavy_pins
    {G : Fin t → KGraph (m + 2) X} {U : Finset (Fin t → X)}
    (hU : (pi G).Independent U) {r ε s₀ τ : ℝ}
    (hr : 0 < r) (hrsmall : 3 * r ≤ 1 / 4) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card X))
    (hm : m < Fintype.card X) (horder : 2 * m ≤ Fintype.card X)
    (herr : ∀ j ≤ m, error (Fin j) X ≤ ε)
    (hlarge : 1024 * (3 * r) ^ 2 ≤ s₀)
    (hsmall₁ : (m : ℝ) * ε ≤ s₀ ^ m / 2)
    (hsmall₂ : 128 * ε ^ 2 ≤ s₀ ^ (m + 1))
    (hthreshold : τ ≤ (1 / 64 : ℝ) * (s₀ / (3 * r)) ^ (3 / 2 : ℝ))
    (hdelete : s₀ + ((m + 2 : ℕ) : ℝ) / Fintype.card X ≤
      mass (piWeight (fun _ : Fin t => uniformWeight X)) U) :
    ∃ pins : Fin (m + 2) ↪ Fin t × X, ∀ j,
      τ ≤ coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) (pins j).1 (pins j).2 := by
  let instX : Nonempty X := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hm)
  have hs₀ : 0 < s₀ := (show 0 < 1024 * (3 * r) ^ 2 by positivity).trans_le hlarge
  apply exists_heavy_pins_of_remainders U (m + 2) hτ
  intro B hB
  have hcard : (B.card : ℝ) / Fintype.card X ≤ ((m + 2 : ℕ) : ℝ) / Fintype.card X :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hB.le) (Nat.cast_nonneg _)
  have hlower : s₀ ≤ mass (piWeight (fun _ : Fin t => uniformWeight X)) (deletePins U B) := by
    have hl := mass_deletePins_lower U B
    linarith only [hl, hcard, hdelete]
  have hrem : (pi G).Independent (deletePins U B) := by
    intro e he hsub
    exact hU e he (hsub.trans Finset.sdiff_subset)
  have hpow (j : ℕ) := pow_le_pow_left₀ hs₀.le hlower j
  obtain ⟨i, a, hia⟩ := hrem.exists_product_heavy_section hr hrsmall hε hG hm horder herr
    (hlarge.trans hlower) (hsmall₁.trans (div_le_div_of_nonneg_right (hpow m) (by norm_num)))
    (hsmall₂.trans (hpow (m + 1)))
  refine ⟨(i, a), hthreshold.trans (LE.le.trans ?_ hia)⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.rpow_le_rpow (div_nonneg hs₀.le (by positivity))
    (div_le_div_of_nonneg_right hlower (by positivity)) (by norm_num)

end SingletonTransfer.KGraph
