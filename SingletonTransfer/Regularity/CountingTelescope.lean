module

public import SingletonTransfer.Regularity.Relative

/-!
# Counting simultaneous finite constraints

A one-constraint discrepancy estimate, valid after imposing any subset
of the remaining constraints, controls the total count by the product
of the densities. The proof replaces one actual constraint at a time;
densities in `[0,1]` do not amplify the errors already accumulated.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Counting

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {X : Type u} {J : Type v} [DecidableEq X] [DecidableEq J]

/-- The actual points of `Ω` satisfying all constraints indexed by `S`. -/
def constraintsDomain (Ω : Finset X) (E : J → Finset X) (S : Finset J) : Finset X :=
  Ω.filter fun x => ∀ j ∈ S, x ∈ E j

omit [DecidableEq J] in
@[simp] theorem mem_constraintsDomain (Ω : Finset X) (E : J → Finset X)
    (S : Finset J) (x : X) :
    x ∈ constraintsDomain Ω E S ↔ x ∈ Ω ∧ ∀ j ∈ S, x ∈ E j := by
  simp only [constraintsDomain, Finset.mem_filter]

omit [DecidableEq J] in
theorem constraintsDomain_subset (Ω : Finset X) (E : J → Finset X) (S : Finset J) :
    constraintsDomain Ω E S ⊆ Ω := Finset.filter_subset _ _

omit [DecidableEq J] in
@[simp] theorem constraintsDomain_empty (Ω : Finset X) (E : J → Finset X) :
    constraintsDomain Ω E ∅ = Ω := by
  simp [constraintsDomain]

theorem constraintsDomain_insert (Ω : Finset X) (E : J → Finset X)
    (j : J) (S : Finset J) :
    constraintsDomain Ω E (insert j S) = E j ∩ constraintsDomain Ω E S := by
  ext x
  simp [mem_constraintsDomain, and_left_comm]

omit [DecidableEq J] in
theorem constraintsDomain_antitone (Ω : Finset X) (E : J → Finset X)
    {S T : Finset J} (hST : S ⊆ T) :
    constraintsDomain Ω E T ⊆ constraintsDomain Ω E S := by
  intro x hx
  obtain ⟨hxΩ, hxT⟩ := (mem_constraintsDomain Ω E T x).mp hx
  exact (mem_constraintsDomain Ω E S x).mpr ⟨hxΩ, fun j hj => hxT j (hST hj)⟩

/-- Telescoping actual constraints gives a product count with additive
error, provided each one-constraint estimate holds after any subset of
the other constraints has been imposed. -/
theorem card_approx_product (Ω : Finset X) (E : J → Finset X) (H : Finset J)
    (d ε : J → ℝ) (hd : ∀ j ∈ H, d j ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j ∈ H, ∀ S : Finset J, S ⊆ H → j ∉ S →
      |discrepancy (E j) (constraintsDomain Ω E S) (d j)| ≤ ε j) :
    |((constraintsDomain Ω E H).card : ℝ) - (∏ j ∈ H, d j) * Ω.card| ≤
      ∑ j ∈ H, ε j := by
  revert hd hstep
  induction H using Finset.induction_on with
  | empty =>
      intro _ _
      simp
  | @insert j H hj ih =>
      intro hd hstep
      have hdj := hd j (Finset.mem_insert_self j H)
      have hIH := ih
        (fun i hi => hd i (Finset.mem_insert_of_mem hi))
        (fun i hi S hS hiS => hstep i (Finset.mem_insert_of_mem hi) S
          (hS.trans (Finset.subset_insert j H)) hiS)
      have hnew := hstep j (Finset.mem_insert_self j H) H
        (Finset.subset_insert j H) hj
      rw [constraintsDomain_insert, Finset.prod_insert hj, Finset.sum_insert hj]
      have heq : ((E j ∩ constraintsDomain Ω E H).card : ℝ) -
          (d j * ∏ i ∈ H, d i) * Ω.card =
          discrepancy (E j) (constraintsDomain Ω E H) (d j) +
            d j * (((constraintsDomain Ω E H).card : ℝ) -
              (∏ i ∈ H, d i) * Ω.card) := by
        dsimp only [discrepancy]
        ring
      rw [heq]
      calc
        _ ≤ |discrepancy (E j) (constraintsDomain Ω E H) (d j)| +
            |d j * (((constraintsDomain Ω E H).card : ℝ) -
              (∏ i ∈ H, d i) * Ω.card)| := abs_add_le _ _
        _ = |discrepancy (E j) (constraintsDomain Ω E H) (d j)| +
            d j * |((constraintsDomain Ω E H).card : ℝ) -
              (∏ i ∈ H, d i) * Ω.card| := by
          rw [abs_mul, abs_of_nonneg hdj.1]
        _ ≤ ε j + |((constraintsDomain Ω E H).card : ℝ) -
              (∏ i ∈ H, d i) * Ω.card| :=
          add_le_add hnew (by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right hdj.2 (abs_nonneg _))
        _ ≤ ε j + ∑ i ∈ H, ε i := add_le_add le_rfl hIH

/-- The same product estimate with the remaining index set expressed by
erasing the constraint currently being replaced. -/
theorem card_approx_product_of_erase (Ω : Finset X) (E : J → Finset X)
    (H : Finset J) (d ε : J → ℝ)
    (hd : ∀ j ∈ H, d j ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j ∈ H, ∀ S : Finset J, S ⊆ H.erase j →
      |discrepancy (E j) (constraintsDomain Ω E S) (d j)| ≤ ε j) :
    |((constraintsDomain Ω E H).card : ℝ) - (∏ j ∈ H, d j) * Ω.card| ≤
      ∑ j ∈ H, ε j := by
  apply card_approx_product Ω E H d ε hd
  intro j hj S hSH hjS
  apply hstep j hj S
  intro i hi
  exact Finset.mem_erase.mpr ⟨fun hij => hjS (hij ▸ hi), hSH hi⟩

/-- The lower bound extracted from the actual product-count estimate. -/
theorem card_lower_bound (Ω : Finset X) (E : J → Finset X) (H : Finset J)
    (d ε : J → ℝ) (hd : ∀ j ∈ H, d j ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j ∈ H, ∀ S : Finset J, S ⊆ H → j ∉ S →
      |discrepancy (E j) (constraintsDomain Ω E S) (d j)| ≤ ε j) :
    (∏ j ∈ H, d j) * (Ω.card : ℝ) - ∑ j ∈ H, ε j ≤
      (constraintsDomain Ω E H).card := by
  have h := (abs_le.mp (card_approx_product Ω E H d ε hd hstep)).1
  linarith

/-- A positive predicted count after deducting all errors produces an
actual point satisfying all the constraints. -/
theorem nonempty_of_product_gt_error (Ω : Finset X) (E : J → Finset X)
    (H : Finset J) (d ε : J → ℝ)
    (hd : ∀ j ∈ H, d j ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j ∈ H, ∀ S : Finset J, S ⊆ H → j ∉ S →
      |discrepancy (E j) (constraintsDomain Ω E S) (d j)| ≤ ε j)
    (hpositive : ∑ j ∈ H, ε j < (∏ j ∈ H, d j) * (Ω.card : ℝ)) :
    (constraintsDomain Ω E H).Nonempty := by
  have h := card_lower_bound Ω E H d ε hd hstep
  apply Finset.card_pos.mp
  have hc : (0 : ℝ) < (constraintsDomain Ω E H).card := by linarith
  exact_mod_cast hc

/-- A common one-constraint error gives the expected number-of-constraints
factor, with no exponential loss. -/
theorem card_approx_product_uniform (Ω : Finset X) (E : J → Finset X)
    (H : Finset J) (d : J → ℝ) (ε : ℝ)
    (hd : ∀ j ∈ H, d j ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j ∈ H, ∀ S : Finset J, S ⊆ H → j ∉ S →
      |discrepancy (E j) (constraintsDomain Ω E S) (d j)| ≤ ε) :
    |((constraintsDomain Ω E H).card : ℝ) - (∏ j ∈ H, d j) * Ω.card| ≤
      H.card * ε := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    card_approx_product Ω E H d (fun _ => ε) hd hstep

end SingletonTransfer.Regularity.Counting
