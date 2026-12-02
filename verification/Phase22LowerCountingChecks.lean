module

public import SingletonTransfer.Regularity.LowerCountBudgets
public import SingletonTransfer.Regularity.OverlapFromCounts
public import SingletonTransfer.Regularity.ShadowFaces

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.PartiteComplex
open scoped BigOperators

attribute [local instance] Classical.propDecidable

-- A nullary face has one empty assignment but no proper nonempty constraints.
example {I : Type*} : properFaces (∅ : Finset I) = ∅ := by
  simp [properFaces]

-- A one-vertex boundary is unrestricted.
example {I : Type*} (i : I) : properFaces ({i} : Finset I) = ∅ := by
  ext Y
  simp only [mem_properFaces, Finset.card_singleton, Finset.notMem_empty, iff_false]
  omega

-- The uniform lower budget stays positive when the lower pattern is empty.
example : ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, m ≤ 0 → (m : ℝ) * η ≤ 1 / 4 := by
  simpa using exists_uniform_lower_counting_tolerance 0 (p := 1) (by norm_num)

-- An exact zero shared density does not require division by that density.
example (μ : ℝ) : (0 * μ) ^ 2 ≤ (0 : ℝ) * μ ^ 2 :=
  density_product_sq_le_doubled_product (by constructor <;> norm_num)

-- An edgeless graph retains its vertex type and imposes no lower shadow.
example {I : Type*} [DecidableEq I] [Fintype I] {k : ℕ}
    {V : I → Type*} [∀ i, Fintype (V i)]
    (F : KGraph k I) (hF : F.edges = ∅)
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) :
    (LocalVertices.globalDomain R (lowerShadow F)).card = Fintype.card (∀ i, V i) := by
  rw [lowerShadow_eq_empty_of_no_edges F hF, LocalVertices.globalDomain_empty]
  exact Finset.card_univ

-- For ordinary graphs, full singleton classes leave no lower-density loss.
example {I : Type*} [DecidableEq I] [Fintype I]
    (F : KGraph 2 I) (d : ℕ → ℝ) (h1 : d 1 = 1) :
    (∏ Y ∈ lowerShadow F, d Y.card) = 1 := by
  rw [prod_lowerShadow_by_card_from_two F d h1]
  norm_num
