module

public import SingletonTransfer.Transforms.TernaryDegreeBalance
public import SingletonTransfer.Transforms.PhiMaximizer

/-!
# Uniqueness of the actual optimal root-mass vector

The root and data inequalities force the total mass to be the unique
maximizer. The retained square-sum inequality then forces equality in
Cauchy--Schwarz, hence every individual root has the same mass.
-/

@[expose] public section

namespace SingletonTransfer

open scoped BigOperators

theorem sum_centered_root_squares (q : ℕ) (hq : 0 < q) (v : Fin q → ℝ) :
    (∑ i, (v i - (∑ j, v j) / q) ^ 2) =
      (∑ i, v i ^ 2) - (∑ i, v i) ^ 2 / q := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem sum_root_sq_ge (q : ℕ) (hq : 0 < q) (v : Fin q → ℝ) :
    (∑ i, v i) ^ 2 / q ≤ ∑ i, v i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
    (fun _ => (1 : ℝ)) v
  have h' : (∑ i, v i) ^ 2 ≤ (q : ℝ) * ∑ i, v i ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using h
  exact (div_le_iff₀ (Nat.cast_pos.mpr hq : (0 : ℝ) < q)).mpr
    (by simpa only [mul_comm] using h')

theorem ternary_degrees_eq_phi_at_crossing (q : ℕ) (hq : 5 ≤ q)
    {a s : ℝ} (ha : a ≤ 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hcross : ternaryDegreeGap q a s = 0) :
    ternaryRootDegree q s = phi q 3 a ∧ ternaryDataDegree q a s = phi q 3 a := by
  have hqpos : 0 < q := by omega
  have heq : ternaryDataDegree q a s = ternaryRootDegree q s := by
    rw [ternaryDegreeGap_eq q hqpos] at hcross
    exact sub_eq_zero.mp hcross
  have hmax := phi_eq_at_ternary_degree_crossing q hq ha hs hcross
  rw [phiObjective_three_eq_degree_average q hqpos, heq] at hmax
  have hroot : ternaryRootDegree q s = phi q 3 a := by nlinarith only [hmax]
  exact ⟨hroot, heq.trans hroot⟩

/-- There is only one root-mass vector attaining both actual degree
constraints. This includes the endpoint `a=1`. -/
theorem eq_ternary_balance_of_mass_bounds (q : ℕ) (hq : 5 ≤ q)
    {a s : ℝ} (ha : a ≤ 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hcross : ternaryDegreeGap q a s = 0) (v : Fin q → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hvsum : ∑ i, v i ≤ 1)
    (hroot : phi q 3 a ≤ ternaryRootDegree q (∑ i, v i))
    (hdata : phi q 3 a ≤ 1 - (∑ i, v i ^ 2) -
      (1 - a) * (1 - ∑ i, v i) ^ 2) :
    (∑ i, v i) = s ∧ ∀ i, v i = s / q := by
  let S : ℝ := ∑ i, v i
  let S₂ : ℝ := ∑ i, v i ^ 2
  have hqpos : 0 < q := by omega
  have hS : S ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Finset.sum_nonneg fun i _ => hv i, hvsum⟩
  have hsecond : S ^ 2 / q ≤ S₂ := sum_root_sq_ge q hqpos v
  have hB : phi q 3 a ≤ ternaryDataDegree q a S := by
    unfold ternaryDataDegree
    change phi q 3 a ≤ 1 - S₂ - (1 - a) * (1 - S) ^ 2 at hdata
    linarith only [hsecond, hdata]
  have hmaxS : phiObjective q 3 a S = phi q 3 a := by
    apply le_antisymm (phiObjective_le_phi q 3 a hS)
    have hA := mul_le_mul_of_nonneg_left hroot hS.1
    have hB' := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hS.2)
    rw [phiObjective_three_eq_degree_average q hqpos]
    change S * phi q 3 a ≤ S * ternaryRootDegree q S at hA
    nlinarith only [hA, hB']
  have hmaxs := phi_eq_at_ternary_degree_crossing q hq ha hs hcross
  have hsum : S = s := by
    apply (strictConcaveOn_phiObjective q 1 (by omega) (by omega) ha).eq_of_isMaxOn
      _ _ hS hs
    · intro x hx
      rw [hmaxS]
      exact phiObjective_le_phi q 3 a hx
    · intro x hx
      rw [← hmaxs]
      exact phiObjective_le_phi q 3 a hx
  have hbalanced : ternaryDataDegree q a s = phi q 3 a := by
    have heq : ternaryDataDegree q a s = ternaryRootDegree q s := by
      rw [ternaryDegreeGap_eq q hqpos] at hcross
      exact sub_eq_zero.mp hcross
    rw [phiObjective_three_eq_degree_average q hqpos, ← heq] at hmaxs
    nlinarith only [hmaxs]
  have hsquare : S₂ = S ^ 2 / q := by
    apply le_antisymm _ hsecond
    unfold ternaryDataDegree at hbalanced
    change phi q 3 a ≤ 1 - S₂ - (1 - a) * (1 - S) ^ 2 at hdata
    rw [hsum] at hdata ⊢
    linarith only [hdata, hbalanced]
  have hvariance : (∑ i, (v i - S / q) ^ 2) = 0 := by
    rw [sum_centered_root_squares q hqpos]
    change S₂ - S ^ 2 / q = 0
    rw [hsquare, sub_self]
  refine ⟨hsum, ?_⟩
  intro i
  have hi := Finset.single_le_sum (fun j _ => sq_nonneg (v j - S / q))
    (Finset.mem_univ i)
  rw [hvariance] at hi
  have he : v i - S / q = 0 := (sq_eq_zero_iff).mp (le_antisymm hi (sq_nonneg _))
  rw [hsum] at he
  exact sub_eq_zero.mp he

end SingletonTransfer
