module

public import SingletonTransfer.Structure.CanonicalJoinShadow
public import Mathlib.Algebra.BigOperators.Field

/-!
# Exact finite density of the canonical join shadow

Counting actual ordered shadow pairs gives an exact formula. Besides the
squares of the root proportions, the only correction is the data diagonal.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v w
variable {m : ℕ} {D : Type u} {I : Type v} {R : I → Type w}
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

omit [DecidableEq D] [∀ i, DecidableEq (R i)] in
private theorem sum_sameRoot_indicator :
    (∑ x : JoinVertex D R, ∑ y : JoinVertex D R,
      if joinRootLabel x = joinRootLabel y ∧ joinRootLabel x ≠ none
      then (1 : ℝ) else 0) = ∑ i : I, (Fintype.card (R i) : ℝ) ^ 2 := by
  simp [Fintype.sum_sum_type, Fintype.sum_sigma, joinRootLabel, pow_two]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ _ : R i, (Fintype.card (R i) : ℝ)) = _
  simp

private theorem sum_dataDiagonal_indicator :
    (∑ x : JoinVertex D R, ∑ y : JoinVertex D R,
      if x = y ∧ joinRootLabel x = none then (1 : ℝ) else 0) = Fintype.card D := by
  simp [Fintype.sum_sum_type, Fintype.sum_sigma, joinRootLabel]

/-- The exact ordered pair count, including the finite data diagonal term. -/
theorem shadowTwo_canonicalJoin_count (B : KGraph (m + 2) D)
    (hm : 0 < m) (hq : m + 2 ≤ Fintype.card I)
    (hR : ∀ i, 0 < Fintype.card (R i)) :
    (2 : ℝ) * (canonicalJoin B R).shadowTwo.edges.card + Fintype.card D +
      ∑ i : I, (Fintype.card (R i) : ℝ) ^ 2 =
      (Fintype.card (JoinVertex D R) : ℝ) ^ 2 := by
  have hpoint (x y : JoinVertex D R) :
      (pairCodegree (canonicalJoin B R).shadowTwo x y : ℝ) +
        (if x = y ∧ joinRootLabel x = none then (1 : ℝ) else 0) +
        (if joinRootLabel x = joinRootLabel y ∧ joinRootLabel x ≠ none
          then (1 : ℝ) else 0) = 1 := by
    simp only [pairCodegree_two, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      mem_shadowTwo_canonicalJoin_pair B hm hq hR]
    by_cases hxy : x = y
    · subst y
      by_cases hx : joinRootLabel x = none <;> simp [hx]
    · by_cases he : joinRootLabel x = joinRootLabel y
      · by_cases hx : joinRootLabel y = none <;> simp [hxy, he, hx]
      · simp [hxy, he]
  have hcount : (∑ x : JoinVertex D R, ∑ y : JoinVertex D R,
      (pairCodegree (canonicalJoin B R).shadowTwo x y : ℝ)) =
      2 * (canonicalJoin B R).shadowTwo.edges.card := by
    have h := sum_pairCodegree (canonicalJoin B R).shadowTwo
    rw [show Nat.descFactorial 2 2 = 2 from by decide, Fintype.sum_prod_type] at h
    exact_mod_cast h
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (JoinVertex D R))) rfl
    (fun x _ => Finset.sum_congr (s₁ := (Finset.univ : Finset (JoinVertex D R))) rfl
      (fun y _ => hpoint x y))
  simpa only [Finset.sum_add_distrib, hcount, sum_dataDiagonal_indicator,
    sum_sameRoot_indicator, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, pow_two] using h

/-- Exact normalized shadow count. The conventional binomial-normalized
shadow density differs from this quantity by at most `1/N`. -/
theorem shadowTwo_canonicalJoin_uniformValue (B : KGraph (m + 2) D)
    (hm : 0 < m) (hq : m + 2 ≤ Fintype.card I)
    (hR : ∀ i, 0 < Fintype.card (R i))
    (hN : 0 < Fintype.card (JoinVertex D R)) :
    (canonicalJoin B R).shadowTwo.uniformValue =
      1 - (∑ i : I, ((Fintype.card (R i) : ℝ) / Fintype.card (JoinVertex D R)) ^ 2) -
        (Fintype.card D : ℝ) / (Fintype.card (JoinVertex D R) : ℝ) ^ 2 := by
  have h := shadowTwo_canonicalJoin_count B hm hq hR
  rw [uniformValue_eq]
  norm_num only [Nat.factorial] at *
  have hN' : (Fintype.card (JoinVertex D R) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [div_pow]
  rw [← Finset.sum_div]
  field_simp [hN']
  nlinarith

end SingletonTransfer.KGraph
