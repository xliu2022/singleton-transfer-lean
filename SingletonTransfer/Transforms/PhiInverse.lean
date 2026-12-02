module

public import SingletonTransfer.Transforms.PhiInversePolynomial

/-! The explicit inverse equations and their unique relevant solution. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

open Polynomial Set

theorem phiObjective_eq_rootInverseValue_of_stationary (q k : ℕ) (hk : 0 < k)
    {a s : ℝ} (hzero : phiObjectiveSlope q k a s = 0) :
    phiObjective q k a s = rootInverseValue q k s := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hp : (1-s)^k = (1-s)^(k-1) * (1-s) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hderiv : deriv (bernstein q k) s = -(k : ℝ) * (1-a) * (1-s)^(k-1) := by
    unfold phiObjectiveSlope at hzero
    linarith
  rw [rootInverseValue_eq, hderiv, phiObjective, hp]
  field_simp
  ring

theorem parameter_eq_of_stationary (q k : ℕ) (hk : 0 < k)
    {a s : ℝ} (hs : s < 1) (hzero : phiObjectiveSlope q k a s = 0) :
    a = 1 + deriv (bernstein q k) s / ((k : ℝ) * (1-s)^(k-1)) := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hsR : 1-s ≠ 0 := ne_of_gt (sub_pos.mpr hs)
  have hp : (1-s)^(k-1) ≠ 0 := pow_ne_zero _ hsR
  have hd : deriv (bernstein q k) s = (a-1) * ((k : ℝ) * (1-s)^(k-1)) := by
    unfold phiObjectiveSlope at hzero
    nlinarith only [hzero]
  rw [hd, mul_div_cancel_right₀ _ (mul_ne_zero hkR hp)]
  ring

/-- Every input at most one has the exact stationarity and inverse equations,
including the endpoint a=1, whose parameter is zero. -/
theorem exists_phi_inverse_parameter (q n : ℕ) (hq : n+2 ≤ q)
    (hthreshold : n*(n+1) < q) {a : ℝ} (ha : a ≤ 1) :
    ∃ s ∈ Ico (0 : ℝ) 1,
      phiObjectiveSlope q (n+2) a s = 0 ∧
      phi q (n+2) a = rootInverseValue q (n+2) s ∧
      a = 1 + deriv (bernstein q (n+2)) s / ((n+2 : ℕ) * (1-s)^(n+1)) := by
  by_cases ha1 : a = 1
  · subst a
    refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_, ?_, ?_⟩
    · simp [phiObjectiveSlope_zero q (n+2) (show 0 < q by omega)]
    · rw [phi_one q (n+2) (by omega), rootInverseValue_zero q (n+2) (by omega)]
    · simp [deriv_bernstein_zero q (n+2) (show 0 < q by omega)]
  · obtain ⟨s,hs,hvalue,hzero,_⟩ := exists_phi_maximizer_interior q n hq hthreshold
      (lt_of_le_of_ne ha ha1)
    refine ⟨s, ⟨hs.1.le,hs.2⟩, hzero, ?_, ?_⟩
    · exact hvalue.trans (phiObjective_eq_rootInverseValue_of_stationary q (n+2) (by omega) hzero)
    · simpa only [show n+2-1 = n+1 by omega] using
        parameter_eq_of_stationary q (n+2) (by omega) hs.2 hzero

/-- On the relevant interval the first inverse equation has exactly one root. -/
theorem exists_unique_phi_inverse_root (q n : ℕ) (hq : n+2 ≤ q)
    (hthreshold : n*(n+1) < q) {a : ℝ} (ha : a ≤ 1) :
    ∃! s : ℝ, s ∈ Ico (0 : ℝ) 1 ∧ rootInverseValue q (n+2) s = phi q (n+2) a := by
  obtain ⟨s,hs,_,hv,_⟩ := exists_phi_inverse_parameter q n hq hthreshold ha
  refine ⟨s, ⟨hs,hv.symm⟩, ?_⟩
  intro t ht
  exact (strictAntiOn_rootInverseValue q n hq hthreshold).injOn ht.1 hs
    (ht.2.trans hv)

/-- Substitution of the unique root recovers the original input. -/
theorem phi_inverse_formula (q n : ℕ) (hq : n+2 ≤ q)
    (hthreshold : n*(n+1) < q) {a s : ℝ} (ha : a ≤ 1)
    (hs : s ∈ Ico (0 : ℝ) 1) (hvalue : rootInverseValue q (n+2) s = phi q (n+2) a) :
    a = 1 + deriv (bernstein q (n+2)) s / ((n+2 : ℕ) * (1-s)^(n+1)) := by
  obtain ⟨t,ht,_,hv,haeq⟩ := exists_phi_inverse_parameter q n hq hthreshold ha
  have he : s = t := (strictAntiOn_rootInverseValue q n hq hthreshold).injOn hs ht
    (hvalue.trans hv)
  simpa only [he] using haeq

theorem rootInversePolynomial_nonconstant (q n : ℕ) (hq : n+2 ≤ q)
    (hthreshold : n*(n+1) < q) : (rootInversePolynomial q (n+2)).natDegree ≠ 0 := by
  intro hz
  have hp := eq_C_of_natDegree_eq_zero hz
  have hlt := strictAntiOn_rootInverseValue q n hq hthreshold
    (show (0 : ℝ) ∈ Ico 0 1 by constructor <;> norm_num)
    (show (1/2 : ℝ) ∈ Ico 0 1 by constructor <;> norm_num)
    (show (0 : ℝ) < 1/2 by norm_num)
  simp only [rootInverseValue] at hlt
  rw [hp] at hlt
  simp only [aeval_C] at hlt
  exact lt_irrefl _ hlt

end SingletonTransfer
