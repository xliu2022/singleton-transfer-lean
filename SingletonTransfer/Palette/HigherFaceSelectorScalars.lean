module

public import SingletonTransfer.Palette.DirectedSelectorScalars
public import SingletonTransfer.Hypergraph.ProductClosureParameters

/-! # An explicit integer threshold supplies the general face-selector parameters -/

@[expose] public section

namespace SingletonTransfer.Palette

def higherFaceSelectorBound (k h : ℕ) : ℕ :=
  max (2 ^ 100 * h ^ 8) (8 * shadowSelectorLength h * (shadowSelectorLength h).choose k)

theorem productClosureRadius_half_lower :
    (1 / 8388608 : ℝ) < KGraph.productClosureRadius (1 / 2) := by
  have hp : ((1 / 12 : ℝ) ^ (2 : ℝ)) ≤ (1 / 12 : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  rw [Real.rpow_two] at hp
  unfold KGraph.productClosureRadius KGraph.productClosureThreshold
  apply lt_min (by norm_num)
  apply lt_min (by norm_num)
  norm_num only [show (1 / 2 : ℝ) / 6 = 1 / 12 by norm_num]
  nlinarith only [hp]

theorem higher_face_selector_scalars {k h q : ℕ} (hh : 1 ≤ h) (hk : k ≤ h)
    (hq : higherFaceSelectorBound k h ≤ q) :
    DirectedSelectorScalars q h ∧
    directedGuardDeficit q < KGraph.productClosureRadius (1 / 2) ∧
    k ≤ shadowSelectorLength h ∧
    (shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ) *
      (2 * directedGuardDeficit q) < 1 ∧ 1 ≤ q.choose 2 := by
  have hmain : 2 ^ 100 * h ^ 8 ≤ q := (le_max_left _ _).trans hq
  have hclique : 8 * shadowSelectorLength h * (shadowSelectorLength h).choose k ≤ q :=
    (le_max_right _ _).trans hq
  let S := directed_selector_scalars hh hmain
  have hqbig : (2 : ℝ) ^ 100 ≤ q := (shadowSelector_q_bounds hh hmain).1
  have hqpos : (0 : ℝ) < q := (by norm_num : (0 : ℝ) < 2 ^ 100).trans_le hqbig
  have hq2 : 2 ≤ q := by
    exact_mod_cast (show (2 : ℝ) ≤ q from (by norm_num : (2 : ℝ) ≤ 2 ^ 100).trans hqbig)
  have hr : directedGuardDeficit q ≤ 1 / (q : ℝ) :=
    (le_div_iff₀ hqpos).mpr (by linarith only [S.root_capacity])
  have hC : 0 ≤ (shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ) := by positivity
  have hbound : 8 * (shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ) ≤ q := by
    exact_mod_cast hclique
  have hfrac : (shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ) *
      (2 * directedGuardDeficit q) ≤ 1 / 4 := by
    have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 *
      ((shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ)) by positivity)
    have hd : 2 * ((shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ)) /
        (q : ℝ) ≤ 1 / 4 := (div_le_iff₀ hqpos).mpr (by linarith only [hbound])
    calc
      _ = 2 * ((shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ)) *
          directedGuardDeficit q := by ring
      _ ≤ 2 * ((shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ)) *
          (1 / (q : ℝ)) := hm
      _ = 2 * ((shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ)) /
          (q : ℝ) := by ring
      _ ≤ 1 / 4 := hd
  refine ⟨S, S.deficit_small.trans productClosureRadius_half_lower, ?_,
    hfrac.trans_lt (by norm_num), Nat.succ_le_iff.mpr (Nat.choose_pos hq2)⟩
  exact hk.trans ((show h ≤ 2 * h by omega).trans S.length_twice)

end SingletonTransfer.Palette
