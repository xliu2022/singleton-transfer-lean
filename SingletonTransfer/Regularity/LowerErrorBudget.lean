module

public import SingletonTransfer.Regularity.Relative
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Positive lower-error choices for counting and test conversion

Finite minima give positive tolerances below all requested local errors.
The counting budget uses `1 + sum(weights)`, so it also covers an empty
family of lower layers. All choices are pointwise in the output parameter
vector; no monotonicity of the prescribed functions is used.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {J : Type u} [Fintype J]

/-- The minimum of one and a finite family, also defined for an empty family. -/
def finiteLowerBound (f : J → ℝ) : ℝ :=
  (Finset.univ : Finset (Option J)).inf' ⟨none, Finset.mem_univ _⟩
    (fun j => j.elim 1 f)

theorem finiteLowerBound_pos (f : J → ℝ) (hf : ∀ j, 0 < f j) :
    0 < finiteLowerBound f := by
  apply (Finset.lt_inf'_iff (f := fun j : Option J => j.elim (1 : ℝ) f)
    ⟨none, Finset.mem_univ _⟩).mpr
  intro j _
  cases j with
  | none => norm_num
  | some j => exact hf j

theorem finiteLowerBound_le_one (f : J → ℝ) : finiteLowerBound f ≤ 1 :=
  Finset.inf'_le (fun j : Option J => j.elim 1 f) (Finset.mem_univ none)

theorem finiteLowerBound_le (f : J → ℝ) (j : J) : finiteLowerBound f ≤ f j :=
  Finset.inf'_le (fun i : Option J => i.elim 1 f) (Finset.mem_univ (some j))

/-- A positive function has a finite lower envelope on each bounded box
of output-size vectors, without any monotonicity hypothesis. -/
def lowerErrorEnvelope (f : (J → ℕ) → ℝ) (s : ℕ) : ℝ :=
  finiteLowerBound (fun a : J → Fin (s + 1) => f (fun j => (a j).val))

theorem lowerErrorEnvelope_pos (f : (J → ℕ) → ℝ)
    (hf : ∀ a, 0 < f a) (s : ℕ) : 0 < lowerErrorEnvelope f s :=
  finiteLowerBound_pos _ (fun a => hf (fun j => (a j).val))

theorem lowerErrorEnvelope_le (f : (J → ℕ) → ℝ) (a : J → ℕ) {s : ℕ}
    (ha : ∀ j, a j ≤ s) : lowerErrorEnvelope f s ≤ f a := by
  let b : J → Fin (s + 1) := fun j => ⟨a j, Nat.lt_succ_of_le (ha j)⟩
  exact finiteLowerBound_le
    (fun a : J → Fin (s + 1) => f (fun j => (a j).val)) b

/-- A common one-test tolerance below all target errors and their
square-conversion budgets for `q` tests. -/
def lowerErrorBudget (q : ℕ) (δ : J → ℝ) : ℝ :=
  finiteLowerBound (fun j => min (δ j) (δ j ^ 2)) / (2 : ℝ) ^ q

theorem lowerErrorBudget_pos (q : ℕ) (δ : J → ℝ) (hδ : ∀ j, 0 < δ j) :
    0 < lowerErrorBudget q δ := by
  exact div_pos
    (finiteLowerBound_pos _ (fun j => lt_min (hδ j) (sq_pos_of_pos (hδ j))))
    (pow_pos (by norm_num) q)

theorem lowerErrorBudget_le (q : ℕ) (δ : J → ℝ) (hδ : ∀ j, 0 < δ j) (j : J) :
    lowerErrorBudget q δ ≤ δ j := by
  apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) q)).mpr
  calc
    finiteLowerBound (fun i => min (δ i) (δ i ^ 2)) ≤ δ j :=
      (finiteLowerBound_le _ j).trans (min_le_left _ _)
    _ ≤ δ j * (2 : ℝ) ^ q := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (hδ j).le

theorem lowerErrorBudget_square_le (q : ℕ) (δ : J → ℝ) (j : J) :
    (2 : ℝ) ^ q * lowerErrorBudget q δ ≤ δ j ^ 2 := by
  have hp : (2 : ℝ) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    _ = finiteLowerBound (fun i => min (δ i) (δ i ^ 2)) := by
      rw [lowerErrorBudget, mul_comm, div_mul_cancel₀ _ hp]
    _ ≤ δ j ^ 2 := (finiteLowerBound_le _ j).trans (min_le_right _ _)

/-- A lower one-test error preserves any nonnegative weighted counting budget. -/
theorem sum_weight_lowerErrorBudget_le (w : J → ℕ) (q : ℕ) (δ : J → ℝ)
    (hδ : ∀ j, 0 < δ j) {B : ℝ} (hbudget : (∑ j, (w j : ℝ) * δ j) ≤ B) :
    (∑ j, (w j : ℝ) * lowerErrorBudget q δ) ≤ B := by
  refine (Finset.sum_le_sum (fun j _ => ?_)).trans hbudget
  exact mul_le_mul_of_nonneg_left (lowerErrorBudget_le q δ hδ j) (Nat.cast_nonneg _)

/-- A uniform counting tolerance with total weighted error at most `σ/L`. -/
def countingErrorBudget (w : J → ℕ) (L σ : ℝ) : ℝ :=
  σ / (L * (1 + ∑ j, (w j : ℝ)))

theorem countingErrorBudget_pos (w : J → ℕ) {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ) :
    0 < countingErrorBudget w L σ := by
  have hsum : (0 : ℝ) ≤ ∑ j, (w j : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  exact div_pos hσ (mul_pos hL (by linarith))

theorem sum_countingErrorBudget_le (w : J → ℕ) {L σ : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) :
    (∑ j, (w j : ℝ) * countingErrorBudget w L σ) ≤ σ / L := by
  have hsum : (0 : ℝ) ≤ ∑ j, (w j : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hden : 0 < 1 + ∑ j, (w j : ℝ) := by linarith
  calc
    _ = (∑ j, (w j : ℝ)) * countingErrorBudget w L σ := by
      rw [Finset.sum_mul]
    _ ≤ (1 + ∑ j, (w j : ℝ)) * countingErrorBudget w L σ :=
      mul_le_mul_of_nonneg_right (by linarith) (countingErrorBudget_pos w hL hσ).le
    _ = σ / L := by
      unfold countingErrorBudget
      field_simp

/-- Every parameter vector has an explicit positive lower tolerance and
positive counting tolerances satisfying both required budgets. -/
theorem exists_balanced_lower_error_schedule {A : Type v}
    (w : J → ℕ) (q : A → ℕ) (L : A → ℝ) {σ : ℝ}
    (hσ : 0 < σ) (hL : ∀ a, 0 < L a) :
    ∃ ε : A → ℝ, ∃ δ : A → J → ℝ,
      (∀ a, 0 < ε a) ∧ (∀ a j, 0 < δ a j) ∧
      (∀ a, (∑ j, (w j : ℝ) * δ a j) ≤ σ / L a) ∧
      (∀ a j, ε a ≤ δ a j) ∧
      (∀ a j, (2 : ℝ) ^ q a * ε a ≤ δ a j ^ 2) := by
  let δ (a : A) (_j : J) := countingErrorBudget w (L a) σ
  let ε (a : A) := lowerErrorBudget (q a) (δ a)
  have hδ : ∀ a j, 0 < δ a j := fun a _ => countingErrorBudget_pos w (hL a) hσ
  exact ⟨ε, δ, fun a => lowerErrorBudget_pos (q a) (δ a) (hδ a), hδ,
    fun a => sum_countingErrorBudget_le w (hL a) hσ,
    fun a j => lowerErrorBudget_le (q a) (δ a) (hδ a) j,
    fun a j => lowerErrorBudget_square_le (q a) (δ a) j⟩

end SingletonTransfer.Regularity
