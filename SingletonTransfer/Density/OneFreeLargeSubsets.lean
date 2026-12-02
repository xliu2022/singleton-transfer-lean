module

public import SingletonTransfer.Density.OneFreeRestriction
public import SingletonTransfer.Density.TestTransport

/-! # Uniform forbidden-copy forcing in every sufficiently large vertex subset -/

@[expose] public section

namespace SingletonTransfer

open TestSystem KGraph

universe u v w

variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

theorem KGraph.TestDense.induce_of_large_subset {G : KGraph k V}
    {S : TestSystem k} {d η a ε w₀ : ℝ} (hG : G.TestDense S d η)
    (f : Fin k) (hf : Avoids S f) (hc : CoversOthers S f)
    (ha : a ≤ 1) (hw : 0 ≤ w₀) (hε : 0 ≤ ε)
    (hmargin : 1 - d ≤ (1 - a) * w₀) (herror : η ≤ ε * w₀ ^ k)
    (Z : Finset V) (hZ : w₀ * Fintype.card V ≤ (Z.card : ℝ)) :
    (G.induce Z).TestDense S a ε := by
  apply hG.induce_oneFreeCoordinate_of_bounds Z f hf hc
  · rw [Nat.cast_sub (Finset.card_le_univ Z)]
    have hm := mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg (Fintype.card V))
    have hz := mul_le_mul_of_nonneg_left hZ (sub_nonneg.mpr ha)
    nlinarith
  · calc
      η * (Fintype.card V : ℝ) ^ k ≤ ε * w₀ ^ k * (Fintype.card V : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right herror (pow_nonneg (Nat.cast_nonneg _) k)
      _ = ε * (w₀ * Fintype.card V) ^ k := by rw [mul_pow]; ring
      _ ≤ ε * (Z.card : ℝ) ^ k := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hw (Nat.cast_nonneg _)) hZ k) hε

namespace TestDensity

variable {ι : Type v} {C : ι → Type w}

/-- All thresholds are chosen before the host and before the actual subset. -/
theorem exists_large_subset_forcing (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem k)
    (f : Fin k) (hf : Avoids S f) (hc : CoversOthers S f)
    {a d w₀ : ℝ} (ha : density F S < a) (ha1 : a ≤ 1) (hw : 0 < w₀)
    (hmargin : 1 - d ≤ (1 - a) * w₀) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 0 < N ∧
      ∀ m : ℕ, N ≤ m → ∀ G : KGraph k (Fin m), G.TestDense S d η →
        ∀ Z : Finset (Fin m), w₀ * m ≤ (Z.card : ℝ) →
          ∃ i, Nonempty (Embedding (F i) (G.induce Z)) := by
  have ha0 : 0 ≤ a := (density_nonneg hF S).trans ha.le
  obtain ⟨ε, hε, N₀, hforce⟩ := eventually_embeds_on_finite.{v, w, 0} ha0 ha1 ha
  obtain ⟨N, hN⟩ := exists_nat_gt ((N₀ : ℝ) / w₀ + 1)
  have hNpos : 0 < N := by
    have hnonneg : (0 : ℝ) ≤ (N₀ : ℝ) / w₀ := div_nonneg (Nat.cast_nonneg _) hw.le
    exact_mod_cast (show (0 : ℝ) < N by linarith)
  refine ⟨ε * w₀ ^ k, mul_pos hε (pow_pos hw k), N, hNpos, ?_⟩
  intro m hm G hG Z hZ
  have hm' : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hcut : (N₀ : ℝ) < w₀ * m := by
    have hratio : (N₀ : ℝ) / w₀ < m := by linarith
    have hh := (div_lt_iff₀ hw).mp hratio
    simpa only [mul_comm] using hh
  have hsize : N₀ ≤ Fintype.card Z := by
    simpa only [Fintype.card_coe] using
      (show N₀ ≤ Z.card by exact_mod_cast hcut.le.trans hZ)
  exact hforce Z hsize (G.induce Z)
    (hG.induce_of_large_subset f hf hc ha1 hw.le hε.le hmargin le_rfl Z
      (by simpa only [Fintype.card_fin] using hZ))

end TestDensity

end SingletonTransfer
