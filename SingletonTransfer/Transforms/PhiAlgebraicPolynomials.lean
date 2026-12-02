module

public import SingletonTransfer.Transforms.PhiInverse
public import SingletonTransfer.Transforms.PolynomialExtensionBound

/-! The two actual low-degree equations used for the arithmetic transfer. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

open Polynomial IntermediateField Set

def phiStationarityPolynomial (K : Type*) [Field K] [Algebra ℚ K]
    (q k : ℕ) (a : K) : K[X] :=
  (rootBernsteinPolynomial q k).derivative.map (algebraMap ℚ K) +
    C ((k : K) * (1-a)) * (1-X)^(k-1)

theorem natDegree_phiStationarityPolynomial (K : Type*) [Field K] [Algebra ℚ K]
    (q k : ℕ) (a : K) : (phiStationarityPolynomial K q k a).natDegree ≤ k-1 := by
  have hleft : ((rootBernsteinPolynomial q k).derivative.map
      (algebraMap ℚ K)).natDegree ≤ k-1 :=
    natDegree_map_le.trans ((natDegree_derivative_le _).trans
      (Nat.sub_le_sub_right (natDegree_rootBernsteinPolynomial_le q k) 1))
  have hbase : (1-X : K[X]).natDegree ≤ 1 :=
    natDegree_sub_le_of_le (show (1 : K[X]).natDegree ≤ 1 by simp) natDegree_X_le
  have hright : (C ((k : K)*(1-a)) * (1-X)^(k-1)).natDegree ≤ k-1 :=
    (natDegree_C_mul_le _ _).trans (by simpa using natDegree_pow_le_of_le (k-1) hbase)
  exact (natDegree_add_le_of_le hleft hright).trans (by simp)

theorem aeval_phiStationarityPolynomial (K : IntermediateField ℚ ℝ)
    (q k : ℕ) (a : K) (s : ℝ) :
    aeval s (phiStationarityPolynomial K q k a) = phiObjectiveSlope q k a s := by
  simp [phiStationarityPolynomial, phiObjectiveSlope, deriv_bernstein]

theorem phiStationarityPolynomial_ne_zero (K : IntermediateField ℚ ℝ)
    (q k : ℕ) (hq : 0 < q) (hk : 0 < k) (a : K) (ha : (a : ℝ) < 1) :
    phiStationarityPolynomial K q k a ≠ 0 := by
  intro hz
  have he := aeval_phiStationarityPolynomial K q k a 0
  rw [hz, map_zero, phiObjectiveSlope_zero q k hq] at he
  have hp : (0 : ℝ) < (k : ℝ) * (1-(a : ℝ)) :=
    mul_pos (Nat.cast_pos.mpr hk) (sub_pos.mpr ha)
  linarith

def phiValuePolynomial (K : Type*) [Field K] [Algebra ℚ K]
    (q k : ℕ) (b : K) : K[X] :=
  (rootInversePolynomial q k).map (algebraMap ℚ K) - C b

theorem natDegree_phiValuePolynomial (K : Type*) [Field K] [Algebra ℚ K]
    (q k : ℕ) (hk : 0 < k) (b : K) :
    (phiValuePolynomial K q k b).natDegree ≤ k-1 := by
  have hleft : ((rootInversePolynomial q k).map (algebraMap ℚ K)).natDegree ≤ k-1 :=
    natDegree_map_le.trans (natDegree_rootInversePolynomial q k hk)
  exact (natDegree_sub_le_of_le hleft (show (C b).natDegree ≤ k-1 by simp)).trans (by simp)

theorem aeval_phiValuePolynomial (K : IntermediateField ℚ ℝ)
    (q k : ℕ) (b : K) (s : ℝ) :
    aeval s (phiValuePolynomial K q k b) = rootInverseValue q k s - b := by
  simp [phiValuePolynomial, rootInverseValue]

theorem phiValuePolynomial_ne_zero (K : Type*) [Field K] [Algebra ℚ K]
    (q n : ℕ) (hq : n+2 ≤ q) (hthreshold : n*(n+1) < q) (b : K) :
    phiValuePolynomial K q (n+2) b ≠ 0 := by
  intro hz
  have he : (rootInversePolynomial q (n+2)).map (algebraMap ℚ K) = C b := sub_eq_zero.mp hz
  have hd := congrArg natDegree he
  simp only [natDegree_map, natDegree_C] at hd
  exact rootInversePolynomial_nonconstant q n hq hthreshold hd

/-- Rational polynomial evaluation stays in every field containing its argument. -/
theorem rational_aeval_mem (K : IntermediateField ℚ ℝ)
    (L : IntermediateField K ℝ) {s : ℝ} (hs : s ∈ L) (p : ℚ[X]) :
    aeval s p ∈ L := by
  have hsub : Algebra.adjoin K ({s} : Set ℝ) ≤ L.toSubalgebra :=
    Algebra.adjoin_le (by
      intro x hx
      change x ∈ L
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact hs)
  have hm := hsub ((p.map (algebraMap ℚ K)).aeval_mem_adjoin_singleton K s)
  simpa only [aeval_map_algebraMap, IntermediateField.mem_toSubalgebra] using hm

end SingletonTransfer
