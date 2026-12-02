module

public import SingletonTransfer.Regularity.RankOriginalHostErrorBudget

/-! # Numerical loss and source budgets for original-host face extraction -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

theorem pinned_palette_loss_bounds {d g : ℝ} (hd : 0 ≤ d) (hg : 0 < g)
    (hdg : d + g ≤ 1) :
    0 < g / 64 ∧ g / 64 < 1 / 2 ∧
      0 ≤ d + g / 4 ∧ d + g / 4 ≤ 1 ∧
      0 < g / 8 ∧ g / 8 ≤ 1 ∧
      d + g / 4 + g / 64 ≤ d + g / 2 ∧
      g / 64 ≤ d + g := by
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> linarith

theorem pinned_palette_density_margin {d g x : ℝ} (hd : 0 ≤ d) (hg : 0 < g)
    (hdg : d + g ≤ 1) (hx : x ≤ g / 64) :
    d + g / 4 ≤ d + g - g / 64 - g / 64 - x - g / 64 - g / 64 -
      (1 + g / 64) * (g / 64) := by
  have hsq : (g / 64) ^ 2 ≤ g / 64 := by nlinarith
  nlinarith only [hg, hx, hsq]

theorem exists_source_comparison_parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ γ θ : ℝ, 0 < γ ∧ 0 < θ ∧ γ ≤ ε ∧ γ + θ + θ / ε ≤ ε := by
  let θ := min (ε / 4) (ε ^ 2 / 4)
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ₁ : θ ≤ ε / 4 := min_le_left _ _
  have hθ₂ : θ / ε ≤ ε / 4 := by
    apply (div_le_iff₀ hε).mpr
    calc
      θ ≤ ε ^ 2 / 4 := min_le_right _ _
      _ = ε / 4 * ε := by ring
  exact ⟨ε / 4, θ, by positivity, hθ, by linarith, by linarith⟩

namespace RankHostGeometry

universe u v

def cofaceHostError (r U : ℕ) (κ : ℝ) : ℝ := κ / (2 * U : ℝ) ^ (r + 2)

theorem cofaceHostError_pos (r : ℕ) {U : ℕ} (hU : 0 < U) {κ : ℝ}
    (hκ : 0 < κ) : 0 < cofaceHostError r U κ := by
  unfold cofaceHostError
  positivity

theorem cofaceHostError_mul_pow_le {r : ℕ} {Host : Type v} [Fintype Host]
    (S : RankHostGeometry.{u, v} r Host) {U : ℕ} {κ : ℝ}
    (hU : 0 < U) (hκ : 0 ≤ κ) (hcomplex : S.complexity ≤ U)
    (hdiscard : S.DiscardBudget (1 / 2)) :
    cofaceHostError r U κ * (Fintype.card Host : ℝ) ^ (r + 2) ≤
      κ * Fintype.card S.Index * (S.order : ℝ) ^ (r + 2) := by
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (Fintype.card Host))
    (S.host_card_le_twice_complexity_order hcomplex hdiscard) (r + 2)
  have hbase : (0 : ℝ) < 2 * U := by positivity
  calc
    _ ≤ cofaceHostError r U κ * (2 * U * S.order : ℝ) ^ (r + 2) :=
      mul_le_mul_of_nonneg_left hpow (div_nonneg hκ (pow_pos hbase _).le)
    _ = κ * (S.order : ℝ) ^ (r + 2) := by
      unfold cofaceHostError
      rw [mul_pow (2 * (U : ℝ)) (S.order : ℝ) (r + 2), ← mul_assoc,
        div_mul_cancel₀ _ (ne_of_gt (pow_pos hbase _))]
    _ ≤ κ * Fintype.card S.Index * (S.order : ℝ) ^ (r + 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have ht : (1 : ℝ) ≤ Fintype.card S.Index := Nat.one_le_cast.mpr S.index_pos
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht hκ

end RankHostGeometry
end SingletonTransfer.Regularity
