module

public import SingletonTransfer.Constructions.RootCoordinateCapacity

/-!
# Scalar mass constraints for actual near-extremal root palettes

The second inequality retains the full sum of squared root masses.
It supplies the variance information needed for stability, including the
cases of empty root blocks and an empty data block.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u
variable {q : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

theorem CoordinateDegreeAtLeast.rootExtension_mass_bounds
    (P : Palette 3 V) (hq : 5 ≤ q) {w : V ⊕ Fin q → ℝ}
    (hw : IsProbabilityWeight w) {d a : ℝ}
    (hd : (P.rootExtension q).CoordinateDegreeAtLeast w d)
    (ha : coordinateDegreeCapacity P ≤ a) :
    d ≤ ternaryRootDegree q (∑ r : Fin q, w (Sum.inr r)) ∧
      d ≤ 1 - (∑ r : Fin q, w (Sum.inr r) ^ 2) -
        (1 - a) * (1 - ∑ r : Fin q, w (Sum.inr r)) ^ 2 := by
  let S : ℝ := ∑ r : Fin q, w (Sum.inr r)
  let T : ℝ := ∑ x : V, w (Sum.inl x)
  let S₂ : ℝ := ∑ r : Fin q, w (Sum.inr r) ^ 2
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hqpos
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ => hw.1 (Sum.inr r)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun x _ => hw.1 (Sum.inl x)
  have htotal : T + S = 1 := by
    simpa only [T, S, Fintype.sum_sum_type] using hw.2
  have hS : S ∈ Set.Icc (0 : ℝ) 1 := ⟨hS0, by linarith only [htotal, hT0]⟩
  have hT : T = 1 - S := by linarith only [htotal]
  have hd1 : d ≤ 1 :=
    (CoordinateDegreeAtLeast.le_weightedValue (P.rootExtension q) (by decide) hw hd).trans
      (weightedValue_le_one _ hw)
  have hsecond : S ^ 2 / (q : ℝ) ≤ S₂ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
      (fun _ => (1 : ℝ)) (fun r => w (Sum.inr r))
    have h' : S ^ 2 ≤ (q : ℝ) * S₂ := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, S, S₂] using h
    exact (div_le_iff₀ hqR).mpr (by simpa only [mul_comm] using h')
  have hroot : d ≤ ternaryRootDegree q S := by
    by_cases hSpos : 0 < S
    · obtain ⟨r, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q))
        (fun r => w (Sum.inr r)) ⟨⟨0, hqpos⟩, Finset.mem_univ _⟩
      have hsum : S ≤ (q : ℝ) * w (Sum.inr r) := by
        calc
          _ ≤ ∑ _b : Fin q, w (Sum.inr r) :=
            Finset.sum_le_sum fun b hb => hmax b hb
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
      have hrpos : 0 < w (Sum.inr r) := by nlinarith only [hsum, hSpos, hqR]
      have havg : S / (q : ℝ) ≤ w (Sum.inr r) :=
        (div_le_iff₀ hqR).mpr (by simpa only [mul_comm] using hsum)
      have hself : w (Sum.inr r) ^ 2 ≤ S₂ :=
        Finset.single_le_sum (fun b _ => sq_nonneg (w (Sum.inr b))) (Finset.mem_univ r)
      have hdeg := hd (0 : Fin 3) (Sum.inr r) hrpos
      rw [conditionalDegree_rootExtension_root P hw] at hdeg
      exact hdeg.trans (unequal_root_degree_le_ternaryRootDegree q hq hS
        ⟨hw.1 _, hw.le_one _⟩ havg hsecond hself)
    · have hzero : S = 0 := (le_of_not_gt hSpos).antisymm hS0
      simpa only [hzero, ternaryRootDegree, mul_zero, zero_div, sub_zero,
        zero_pow (by decide : 2 ≠ 0)] using hd1
  refine ⟨hroot, ?_⟩
  change d ≤ 1 - S₂ - (1 - a) * (1 - S) ^ 2
  rw [← hT]
  by_cases hTpos : 0 < T
  · let μ : V → ℝ := fun x => w (Sum.inl x) / T
    have hμ : IsProbabilityWeight μ := by
      constructor
      · intro x
        exact div_nonneg (hw.1 _) hT0
      · simp only [μ, div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hTpos.ne'
    obtain ⟨s, x, hx, hleast⟩ := exists_conditionalDegree_le_capacity P (by decide) hμ
    have hxpos : 0 < w (Sum.inl x) := by
      have hxne : w (Sum.inl x) ≠ 0 := by
        intro hz
        simp only [μ, hz, zero_div, lt_self_iff_false] at hx
      exact lt_of_le_of_ne (hw.1 _) (Ne.symm hxne)
    have hscale : w ∘ Sum.inl = fun x => T * μ x := by
      funext x
      exact (mul_div_cancel₀ _ hTpos.ne').symm
    have hdeg := hd s (Sum.inl x) hxpos
    rw [conditionalDegree_rootExtension_data P hw, hscale, conditionalDegree_smul] at hdeg
    have hscaled := mul_le_mul_of_nonneg_left (hleast.trans ha) (sq_nonneg T)
    change d ≤ 1 - T ^ 2 - S₂ + T ^ 2 * conditionalDegree P μ s x at hdeg
    nlinarith only [hdeg, hscaled]
  · have hTzero : T = 0 := (le_of_not_gt hTpos).antisymm hT0
    have hSpos : 0 < ∑ r : Fin q, w (Sum.inr r) := by
      change 0 < S
      linarith only [htotal, hTzero]
    obtain ⟨r, _, hr⟩ := (Finset.sum_pos_iff_of_nonneg (fun r _ => hw.1 (Sum.inr r))).mp hSpos
    have hdeg := hd (0 : Fin 3) (Sum.inr r) hr
    rw [conditionalDegree_rootExtension_root P hw] at hdeg
    have hsquare : w (Sum.inr r) ^ 2 ≤ w (Sum.inr r) := by
      nlinarith only [mul_le_of_le_one_right (hw.1 (Sum.inr r)) (hw.le_one (Sum.inr r))]
    rw [hTzero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    change d ≤ 1 - 2 * w (Sum.inr r) + 2 * w (Sum.inr r) ^ 2 - S₂ at hdeg
    linarith only [hdeg, hsquare]

end SingletonTransfer.Palette
