module

public import SingletonTransfer.Weighted.Kernel
public import SingletonTransfer.Palette.RandomHom

/-!
# Independent sampling with one coordinate fixed

The probability of an assignment is the product of the weights outside the
fixed coordinate. These finite-sum identities include zero vertex weights.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe v w
variable {I : Type v} {X : Type w} [Fintype I] [Fintype X]

/-- The independent experiment in which coordinate `i` has the prescribed value `x`. -/
noncomputable def fixedWeight (μ : X → ℝ) (i : I) (x : X) (t : I → X) : ℝ := by
  classical
  exact if t i = x then ∏ j ∈ Finset.univ.erase i, μ (t j) else 0

/-- Probability of an actual finite collection of tuples in the fixed experiment. -/
noncomputable def fixedSuccess (μ : X → ℝ) (C : Finset (I → X)) (i : I) (x : X) : ℝ :=
  ∑ t ∈ C, fixedWeight μ i x t

omit [Fintype X] in
theorem fixedWeight_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (i : I) (x : X)
    (t : I → X) : 0 ≤ fixedWeight μ i x t := by
  classical
  unfold fixedWeight
  split
  · exact Finset.prod_nonneg fun j _ => hμ (t j)
  · exact le_rfl

omit [Fintype X] in
theorem fixedWeight_eq_zero {μ : X → ℝ} {i : I} {x : X} {t : I → X}
    (h : t i ≠ x) : fixedWeight μ i x t = 0 := by
  classical
  simp [fixedWeight, h]

variable [DecidableEq I]

/-- Split the fixed experiment into the remaining independent coordinates. -/
theorem sum_fixedWeight_mul_split (μ : X → ℝ) (i : I) (x : X)
    (f : (I → X) → ℝ) :
    (∑ t, fixedWeight μ i x t * f t) =
      ∑ r : {j : I // j ≠ i} → X,
        (∏ j, μ (r j)) * f ((Equiv.funSplitAt i X).symm (x, r)) := by
  classical
  let E := Equiv.funSplitAt i X
  have he : (∑ t, fixedWeight μ i x t * f t) =
      ∑ p : X × ({j : I // j ≠ i} → X),
        (if p.1 = x then ∏ j, μ (p.2 j) else 0) * f (E.symm p) := by
    apply Fintype.sum_equiv E
    intro t
    have hp : fixedWeight μ i x t =
        if t i = x then ∏ j : {j : I // j ≠ i}, μ (t j) else 0 := by
      unfold fixedWeight
      split
      · exact Finset.prod_subtype _ (by intro j; simp) _
      · rfl
    change fixedWeight μ i x t * f t =
      (if t i = x then ∏ j : {j : I // j ≠ i}, μ (t j) else 0) * f (E.symm (E t))
    rw [E.symm_apply_apply]
    rw [hp]
  rw [he, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro r _
  simp [ite_mul, E]

private theorem sum_independent_mul_split (μ : X → ℝ) (i : I)
    (f : (I → X) → ℝ) :
    (∑ t : I → X, (∏ j, μ (t j)) * f t) =
      ∑ p : X × ({j : I // j ≠ i} → X),
        (μ p.1 * ∏ j, μ (p.2 j)) * f ((Equiv.funSplitAt i X).symm p) := by
  classical
  apply Fintype.sum_equiv (Equiv.funSplitAt i X)
  intro t
  change (∏ j, μ (t j)) * f t =
    (μ (t i) * ∏ j : {j : I // j ≠ i}, μ (t j)) *
      f ((Equiv.funSplitAt i X).symm ((Equiv.funSplitAt i X) t))
  rw [Equiv.symm_apply_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => μ (t j)) i]

/-- Fixing a coordinate is the pushforward of independent sampling by an update. -/
theorem sum_fixedWeight_mul_update {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (i : I) (x : X) (f : (I → X) → ℝ) :
    (∑ t, fixedWeight μ i x t * f t) =
      ∑ t : I → X, (∏ j, μ (t j)) * f (Function.update t i x) := by
  classical
  rw [sum_fixedWeight_mul_split, sum_independent_mul_split μ i]
  have he (a : X) (r : {j : I // j ≠ i} → X) :
      Function.update ((Equiv.funSplitAt i X).symm (a, r)) i x =
        (Equiv.funSplitAt i X).symm (x, r) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [Equiv.funSplitAt, Equiv.piSplitAt, hj]
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro r _
  simp only [he, mul_assoc, ← Finset.sum_mul, hμ.2, one_mul]

theorem isProbabilityWeight_fixedWeight {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (i : I) (x : X) :
    Palette.IsProbabilityWeight (fixedWeight μ i x) := by
  classical
  refine ⟨fixedWeight_nonneg hμ.1 i x, ?_⟩
  have h := sum_fixedWeight_mul_split μ i x (fun _ => 1)
  simpa only [mul_one, Palette.sum_independent_assignment_weight hμ] using h

theorem sum_independent_mul_eval {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (i : I) (q : X → ℝ) :
    (∑ t : I → X, (∏ j, μ (t j)) * q (t i)) = mean μ q := by
  classical
  rw [sum_independent_mul_split μ i, Fintype.sum_prod_type]
  have he (a : X) (r : {j : I // j ≠ i} → X) :
      ((Equiv.funSplitAt i X).symm (a, r)) i = a := by
    simp [Equiv.funSplitAt, Equiv.piSplitAt]
  simp only [he]
  unfold mean
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_right_comm (μ a), ← Finset.mul_sum,
    Palette.sum_independent_assignment_weight hμ, mul_one]

/-- A fixed coordinate is deterministic; every other coordinate retains law `μ`. -/
theorem sum_fixedWeight_mul_eval {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (i j : I) (x : X) (q : X → ℝ) :
    (∑ t, fixedWeight μ i x t * q (t j)) = if j = i then q x else mean μ q := by
  classical
  rw [sum_fixedWeight_mul_update hμ]
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self, ite_true, ← Finset.sum_mul,
      Palette.sum_independent_assignment_weight hμ, one_mul]
  · simp only [Function.update_of_ne hj, ite_eq_right hj]
    exact sum_independent_mul_eval hμ j q

theorem fixedWeight_marginal {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (i j : I) (x y : X) :
    (∑ t, if t j = y then fixedWeight μ i x t else 0) =
      if j = i then (if x = y then 1 else 0) else μ y := by
  classical
  have h := sum_fixedWeight_mul_eval hμ i j x (fun z => if z = y then 1 else 0)
  simpa [mul_ite, mean] using h

/-- The expected total cost is the fixed cost plus one independent mean for
each of the remaining coordinates. -/
theorem sum_fixedWeight_mul_sum {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (i : I) (x : X) (q : X → ℝ) :
    (∑ t, fixedWeight μ i x t * ∑ j, q (t j)) =
      q x + (Fintype.card I - 1 : ℝ) * mean μ q := by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_fixedWeight_mul_eval hμ]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [ite_true]
  have he (j : {j : I // j ≠ i}) :
      (if j.val = i then q x else mean μ q) = mean μ q := ite_eq_right j.property
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_subtype_compl, Fintype.card_unique]
  have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [Nat.cast_sub (Nat.succ_le_iff.mpr hi), Nat.cast_one]

omit [Fintype X] [DecidableEq I] in
theorem fixedSuccess_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (C : Finset (I → X)) (i : I) (x : X) : 0 ≤ fixedSuccess μ C i x :=
  Finset.sum_nonneg fun t _ => fixedWeight_nonneg hμ i x t

end SingletonTransfer.WeightedKernel
