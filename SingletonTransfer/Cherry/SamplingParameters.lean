module

public import SingletonTransfer.Density.FaceSamplingBounds

/-! A fixed host order makes all link rectangles good with probability at least one half. -/

@[expose] public section

namespace SingletonTransfer.Cherry

theorem link_union_bound_lt_half {n : ℕ} {b : ℝ} (hn : 0 < n)
    (hlarge : 4*Real.log 2 < b*n) :
    (n : ℝ)*(4 : ℝ)^n*Real.exp (-b*(n : ℝ)^2) < 1/2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : (n : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast (n.lt_two_pow_self).le
  have hpower : (2 : ℝ)^n*(4 : ℝ)^n = (2 : ℝ)^(3*n) := by
    rw [← mul_pow,show (2 : ℝ)*4 = 2^3 by norm_num,← pow_mul]
  have hexp : (2 : ℝ)^(3*n) = Real.exp ((3*(n : ℝ))*Real.log 2) := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
      ← Real.exp_nat_mul]
    congr 1
    norm_num
  have hnegative : 3*(n : ℝ)*Real.log 2-b*(n : ℝ)^2 < -Real.log 2 := by
    have h := mul_lt_mul_of_pos_right hlarge hn0
    have h' := mul_le_mul_of_nonneg_right hnR hlog.le
    nlinarith only [h,h']
  calc
    _ ≤ (2 : ℝ)^(3*n)*Real.exp (-b*(n : ℝ)^2) := by
      rw [← hpower]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsmall (by positivity)) (Real.exp_pos _).le
    _ = Real.exp (3*(n : ℝ)*Real.log 2-b*(n : ℝ)^2) := by
      rw [hexp,← Real.exp_add]
      congr 1
      ring
    _ < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr hnegative
    _ = 1/2 := by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num

theorem exists_cherry_sampling_size {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ 3*(n : ℝ) ≤ ε*(n : ℝ)^2/2 ∧
      (n : ℝ)*(4 : ℝ)^n*Real.exp (-(ε^2/8)*(n : ℝ)^2) < 1/2 := by
  let b := ε^2/8
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max (N : ℝ) (max 1 (max (6/ε) (4*Real.log 2/b))))
  have hN : (N : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt
    ((le_max_left _ _).trans (le_max_right _ _)) hn
  have hcollision : 6/ε < (n : ℝ) := lt_of_le_of_lt
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hn
  have hlarge : 4*Real.log 2/b < (n : ℝ) := lt_of_le_of_lt
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hn
  have hnpos : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith only [hn1])
  refine ⟨n,Nat.le_of_lt (Nat.cast_lt.mp hN),hnpos,?_,?_⟩
  · have h := (div_lt_iff₀ hε).mp hcollision
    have hm := mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    nlinarith only [hm]
  · apply link_union_bound_lt_half hnpos
    have h := (div_lt_iff₀ hb).mp hlarge
    simpa only [mul_comm] using h

end SingletonTransfer.Cherry
