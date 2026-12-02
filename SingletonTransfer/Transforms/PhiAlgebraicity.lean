module

public import SingletonTransfer.Transforms.PhiAlgebraicPolynomials

/-! Algebraicity and the sharp multiplicative degree bounds for Phi. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

open Polynomial IntermediateField Set

theorem phi_algebraic_degree_forward (q n : ℕ) (hq : n+2 ≤ q)
    (hthreshold : n*(n+1) < q) {a : ℝ} (ha : a ≤ 1) (halg : IsAlgebraic ℚ a) :
    IsAlgebraic ℚ (phi q (n+2) a) ∧
      (minpoly ℚ (phi q (n+2) a)).natDegree ≤ (n+1) * (minpoly ℚ a).natDegree := by
  by_cases ha1 : a = 1
  · subst a
    rw [phi_one q (n+2) (by omega)]
    refine ⟨isAlgebraic_one, ?_⟩
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have halt : a < 1 := lt_of_le_of_ne ha ha1
  obtain ⟨s,hs,hzero,hvalue,_⟩ := exists_phi_inverse_parameter q n hq hthreshold ha
  let K := IntermediateField.adjoin ℚ ({a} : Set ℝ)
  let aK : K := ⟨a, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton a)⟩
  let p : K[X] := phiStationarityPolynomial K q (n+2) aK
  have hp : p ≠ 0 := phiStationarityPolynomial_ne_zero K q (n+2) (by omega) (by omega) aK halt
  have hroot : aeval s p = 0 := by
    rw [show p = phiStationarityPolynomial K q (n+2) aK from rfl,
      aeval_phiStationarityPolynomial]
    exact hzero
  have hdeg : p.natDegree ≤ n+1 := by
    simpa only [show n+2-1 = n+1 by omega] using
      natDegree_phiStationarityPolynomial K q (n+2) aK
  have hb : phi q (n+2) a ∈ IntermediateField.adjoin K ({s} : Set ℝ) := by
    rw [hvalue]
    exact rational_aeval_mem K _
      (IntermediateField.subset_adjoin K _ (Set.mem_singleton s)) (rootInversePolynomial q (n+2))
  exact algebraic_degree_bound_over_parameter halg p hp hroot hdeg hb

theorem phi_algebraic_degree_backward (q n : ℕ) (hq : n+2 ≤ q)
    (hthreshold : n*(n+1) < q) {a : ℝ} (ha : a ≤ 1)
    (halg : IsAlgebraic ℚ (phi q (n+2) a)) :
    IsAlgebraic ℚ a ∧
      (minpoly ℚ a).natDegree ≤ (n+1) * (minpoly ℚ (phi q (n+2) a)).natDegree := by
  obtain ⟨s,hs,_,hvalue,haeq⟩ := exists_phi_inverse_parameter q n hq hthreshold ha
  let b := phi q (n+2) a
  let K := IntermediateField.adjoin ℚ ({b} : Set ℝ)
  let bK : K := ⟨b, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton b)⟩
  let L := IntermediateField.adjoin K ({s} : Set ℝ)
  let p : K[X] := phiValuePolynomial K q (n+2) bK
  have hp : p ≠ 0 := phiValuePolynomial_ne_zero K q n hq hthreshold bK
  have hroot : aeval s p = 0 := by
    rw [show p = phiValuePolynomial K q (n+2) bK from rfl, aeval_phiValuePolynomial]
    exact sub_eq_zero.mpr hvalue.symm
  have hdeg : p.natDegree ≤ n+1 := by
    simpa only [show n+2-1 = n+1 by omega] using
      natDegree_phiValuePolynomial K q (n+2) (by omega) bK
  have hsmem : s ∈ L := IntermediateField.subset_adjoin K _ (Set.mem_singleton s)
  have hamem : a ∈ L := by
    rw [haeq, deriv_bernstein]
    apply L.add_mem L.one_mem
    apply L.div_mem (rational_aeval_mem K L hsmem _)
    exact L.mul_mem (_root_.natCast_mem L (n+2))
      (_root_.pow_mem (L.sub_mem L.one_mem hsmem) (n+1))
  exact algebraic_degree_bound_over_parameter halg p hp hroot hdeg hamem

/-- The polynomial transform preserves algebraicity in both directions. -/
theorem isAlgebraic_phi_iff (q n : ℕ) (hq : n+2 ≤ q)
    (hthreshold : n*(n+1) < q) {a : ℝ} (ha : a ≤ 1) :
    IsAlgebraic ℚ (phi q (n+2) a) ↔ IsAlgebraic ℚ a :=
  ⟨fun h => (phi_algebraic_degree_backward q n hq hthreshold ha h).1,
    fun h => (phi_algebraic_degree_forward q n hq hthreshold ha h).1⟩

theorem transcendental_phi_iff (q n : ℕ) (hq : n+2 ≤ q)
    (hthreshold : n*(n+1) < q) {a : ℝ} (ha : a ≤ 1) :
    Transcendental ℚ (phi q (n+2) a) ↔ Transcendental ℚ a :=
  not_congr (isAlgebraic_phi_iff q n hq hthreshold ha)

/-- Both integer degree bounds, with no division or rounding convention. -/
theorem phi_algebraic_degree_bounds (q n : ℕ) (hq : n+2 ≤ q)
    (hthreshold : n*(n+1) < q) {a : ℝ} (ha : a ≤ 1) (halg : IsAlgebraic ℚ a) :
    (minpoly ℚ a).natDegree ≤ (n+1) * (minpoly ℚ (phi q (n+2) a)).natDegree ∧
      (minpoly ℚ (phi q (n+2) a)).natDegree ≤ (n+1) * (minpoly ℚ a).natDegree := by
  obtain ⟨hb,hforward⟩ := phi_algebraic_degree_forward q n hq hthreshold ha halg
  exact ⟨(phi_algebraic_degree_backward q n hq hthreshold ha hb).2, hforward⟩

/-- The paper's displayed degree inequality for arbitrary uniformity k≥2. -/
theorem phi_algebraic_degree_bounds_real (q k : ℕ) (hk : 2 ≤ k) (hq : k ≤ q)
    (hthreshold : (k-2)*(k-1) < q) {a : ℝ} (ha : a ≤ 1) (halg : IsAlgebraic ℚ a) :
    ((minpoly ℚ a).natDegree : ℝ) / (k-1 : ℕ) ≤
        (minpoly ℚ (phi q k a)).natDegree ∧
      ((minpoly ℚ (phi q k a)).natDegree : ℝ) ≤
        (k-1 : ℕ) * (minpoly ℚ a).natDegree := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  have ht : n*(n+1) < q := by simpa using hthreshold
  obtain ⟨hback,hforward⟩ := phi_algebraic_degree_bounds q n hq ht ha halg
  simp only [show n+2-1 = n+1 by omega]
  constructor
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n+1 : ℕ))).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using hback)
  · exact_mod_cast hforward

end SingletonTransfer
