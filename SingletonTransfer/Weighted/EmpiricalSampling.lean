module

public import SingletonTransfer.Weighted.AlignedSampling
public import SingletonTransfer.Palette.RandomHom
public import SingletonTransfer.Palette.SharpCollision
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Finite sample positions and the sharp birthday bound

The uniform distribution on sample positions has an exact injectivity
probability. The collision estimate uses the manuscript's coefficient
`k.choose 2`, including when fewer than `k` positions are available.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u

noncomputable def uniformFinWeight (m : ℕ) : Fin m → ℝ := fun _ => 1 / (m : ℝ)

theorem isProbabilityWeight_uniformFinWeight {m : ℕ} (hm : 0 < m) :
    Palette.IsProbabilityWeight (uniformFinWeight m) := by
  constructor
  · intro i
    exact div_nonneg (by norm_num) (Nat.cast_nonneg m)
  · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    simp [uniformFinWeight, hmR]

theorem card_injective_position_maps (k m : ℕ)
    [DecidablePred (Function.Injective : (Fin k → Fin m) → Prop)] :
    (Finset.univ.filter (Function.Injective : (Fin k → Fin m) → Prop)).card =
      m.descFactorial k := by
  classical
  calc
    _ = Fintype.card {f : Fin k → Fin m // Function.Injective f} :=
      (Fintype.card_subtype Function.Injective).symm
    _ = Fintype.card (Fin k ↪ Fin m) :=
      Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin m))
    _ = m.descFactorial k := by simp only [Fintype.card_embedding_eq, Fintype.card_fin]

theorem sum_injective_position_constant (k m : ℕ) (a : ℝ)
    [DecidablePred (Function.Injective : (Fin k → Fin m) → Prop)] :
    (∑ f : Fin k → Fin m, if Function.Injective f then a else 0) =
      (m.descFactorial k : ℝ) * a := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, card_injective_position_maps, nsmul_eq_mul]

theorem uniform_rainbow_value (k m : ℕ) :
    Palette.weightedValue (Palette.complete k (Fin m)).rainbowPart (uniformFinWeight m) =
      (m.descFactorial k : ℝ) / (m : ℝ) ^ k := by
  classical
  simp only [Palette.weightedValue, Palette.rainbowPart, Palette.complete,
    uniformFinWeight, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, nsmul_eq_mul]
  simp only [div_pow, one_pow, mul_one_div]
  apply congrArg (fun a : ℕ => (a : ℝ) / (m : ℝ) ^ k)
  convert card_injective_position_maps k m using 1
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The sharp birthday estimate, obtained from the finite collision union
bound for independent uniform choices of positions. -/
theorem one_sub_choose_div_le_descFactorial_div_pow {m : ℕ} (hm : 0 < m) (k : ℕ) :
    1 - (k.choose 2 : ℝ) / (m : ℝ) ≤ (m.descFactorial k : ℝ) / (m : ℝ) ^ k := by
  classical
  have hprob := isProbabilityWeight_uniformFinWeight hm
  have hbound := Palette.weightedValue_rainbowPart_ge_choose
    (Palette.complete k (Fin m)) Set.univ hprob
    (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    (fun _ _ => le_rfl) (fun _ _ _ _ _ _ => Set.mem_univ _)
  rw [Palette.weightedValue_complete_eq_one hprob, uniform_rainbow_value] at hbound
  simpa only [mul_one_div] using hbound

/-- A strict lower bound on an expectation is achieved by a positive-weight
sample. -/
theorem exists_pos_weight_of_lt_mean {A : Type u} [Fintype A]
    {μ : A → ℝ} {g : A → ℝ} {c : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hmean : c < mean μ g) :
    ∃ x, 0 < μ x ∧ c < g x := by
  by_contra h
  push Not at h
  have hle : mean μ g ≤ mean μ (fun _ => c) := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : μ x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left
        (h x (lt_of_le_of_ne (hμ.1 x) (Ne.symm hx))) (hμ.1 x)
  rw [mean_const hμ] at hle
  exact (not_lt_of_ge hle) hmean

end SingletonTransfer.WeightedKernel
