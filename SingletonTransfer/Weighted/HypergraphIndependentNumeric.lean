module

public import SingletonTransfer.Weighted.Kernel

/-! # The scalar closing inequality for the hypergraph product mass estimate -/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

theorem hypergraph_independent_mass_numeric {m : ℕ} (hm : 1 ≤ m)
    {r s ε : ℝ} (hr : 0 < r) (hrs : r < s)
    (hsq : (s - r) ^ 2 * s ^ m ≤ 2 * ε ^ 2 * s)
    (hsmall : 20000 * ε ^ 2 ≤ r ^ (m + 3)) :
    s ≤ r + r ^ 2 / 100 := by
  have hs : 0 < s := hr.trans hrs
  have hpow : s ^ m = s ^ (m - 1) * s := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [hpow] at hsq
  have hcancel : (s - r) ^ 2 * s ^ (m - 1) ≤ 2 * ε ^ 2 := by
    apply (mul_le_mul_iff_of_pos_right hs).mp
    simpa only [mul_assoc] using hsq
  have hlower : (s - r) ^ 2 * r ^ (m - 1) ≤ 2 * ε ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrs.le (m - 1))
      (sq_nonneg (s - r))).trans hcancel
  have hrexponent : r ^ (m + 3) = r ^ 4 * r ^ (m - 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hrexponent] at hsmall
  have hscaled := mul_le_mul_of_nonneg_left hlower (by norm_num : (0 : ℝ) ≤ 10000)
  have hclose : 10000 * (s - r) ^ 2 ≤ r ^ 4 := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos hr (m - 1))).mp
    nlinarith only [hscaled, hsmall]
  have hroot : 100 * (s - r) ≤ r ^ 2 := by
    apply (sq_le_sq₀ (by positivity) (sq_nonneg r)).mp
    nlinarith only [hclose]
  linarith

end SingletonTransfer.WeightedKernel
