module

public import SingletonTransfer.Hypergraph.ProductIndependentMass
public import SingletonTransfer.Weighted.ClosureSamplingBudget

/-! # A common order cutoff for the actual independent-set bound -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open WeightedKernel Reduced.Sampling InjectionChannel

universe u

theorem exists_product_independent_order (m : ℕ) {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (X : Type u) [Fintype X] [DecidableEq X] (t : ℕ) [Nonempty (Fin t)],
      N ≤ Fintype.card X → ∀ (G : Fin t → KGraph (m + 3) X) (U : Finset (Fin t → X)),
      (∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card X)) →
      (pi G).Independent U →
        mass (piWeight (fun _ : Fin t => uniformWeight X)) U ≤ r + r ^ 2 / 100 := by
  let h : ℝ := m + 1
  let e := min 1 (min (r ^ (m + 1) / (2 * h)) (r ^ (m + 4) / 20000))
  have hh : 0 < h := by dsimp [h]; positivity
  have he : 0 < e := by dsimp [e]; repeat' apply lt_min; all_goals positivity
  obtain ⟨N, hN, hlarge, herror⟩ := exists_uniform_sampling_order (m + 3) he
  refine ⟨N, hN, ?_⟩
  intro X instFin instDec t instNonempty hn G U hG hU
  let δ : ℝ := 2 * ((m + 3 : ℕ) : ℝ) / Fintype.card X
  obtain ⟨hδ0, hδe⟩ := herror (Fintype.card X) hn
  have hδ : δ ≤ 1 ∧ δ ≤ r ^ (m + 1) / (2 * h) ∧ δ ≤ r ^ (m + 4) / 20000 := by
    simpa only [e, le_min_iff] using hδe
  have hnlarge : 4 * (m + 3) ≤ Fintype.card X := hlarge.trans hn
  have hm : m + 1 < Fintype.card X := by omega
  have herr : ∀ j ≤ m + 1, ∀ _ : Fin t, error (Fin j) X ≤ δ := by
    intro j hj i
    have hjn : Fintype.card (Fin j) < Fintype.card X := by simp only [Fintype.card_fin]; omega
    have hjn2 : 2 * Fintype.card (Fin j) ≤ Fintype.card X := by simp only [Fintype.card_fin]; omega
    have hb := error_le_two_card_div (X := X) hjn hjn2
    rw [Fintype.card_fin] at hb
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show j ≤ m + 3 by omega)) (by norm_num))
      (Nat.cast_nonneg _))
  apply hU.product_mass_le_close (by omega) hr hrhalf hδ0 hG (fun _ => hm) herr
  · have hb := (le_div_iff₀ (show 0 < 2 * h by positivity)).mp hδ.2.1
    have hcast : ((m + 1 : ℕ) : ℝ) = h := by simp only [h, Nat.cast_add, Nat.cast_one]
    rw [hcast]
    nlinarith only [hb]
  · have hsq : δ ^ 2 ≤ δ := by nlinarith only [hδ0, hδ.1]
    have hb := (le_div_iff₀ (by norm_num : (0 : ℝ) < 20000)).mp hδ.2.2
    nlinarith only [hsq, hb]

end SingletonTransfer.KGraph
