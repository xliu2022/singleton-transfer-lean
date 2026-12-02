module

public import SingletonTransfer.Regularity.RationalCountingBudgets
public import SingletonTransfer.Regularity.CompleteComplexFaces

/-! Executable finite face systems and reduced counting schedules. -/

@[expose] public section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators

universe u
variable {J : Type u} [Fintype J] [DecidableEq J]

def rationalCountingFaces (s : ℕ) : Finset (Finset J) :=
  Finset.univ.filter fun X => 0 < X.card ∧ X.card ≤ s

omit [DecidableEq J] in
theorem rationalCountingFaces_eq (s : ℕ) :
    rationalCountingFaces (J := J) s = completeFaces (I := J) s := by
  classical
  ext X
  simp only [rationalCountingFaces, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_completeFaces]

def rationalLowerProduct (k : ℕ) (d : ℕ → ℚ) : ℚ :=
  ∏ Y ∈ rationalCountingFaces (J := J) (k - 1), d Y.card

def rationalReducedLowerTolerance (k : ℕ) (d : ℕ → ℚ) : ℚ :=
  rationalLowerTolerance (rationalCountingFaces (J := J) (k - 1)).card
    (rationalLowerProduct (J := J) k d)

def rationalReducedTestCount {k : ℕ} (F : KGraph k J) (τ : ℚ) (d : ℕ → ℚ) : ℕ :=
  rationalCommonTestCount (rationalCountingFaces (J := J) (k - 1)) F.edges.card τ
    (fun Y => d Y.card)

end SingletonTransfer.Regularity.PartiteComplex
