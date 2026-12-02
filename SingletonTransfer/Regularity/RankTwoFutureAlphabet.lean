module

public import SingletonTransfer.Regularity.HierarchyAlphabetTransport
public import SingletonTransfer.Regularity.ScheduledRankTwoApproximation

/-!
# The constructed pair hierarchy with an arbitrary future triple alphabet

The actual pair hierarchy constructed in phase 31 has an alphabet function
whose unused triple entry is one. This module replaces that future entry
by any requested triple colour count, preserving every actual old label,
decoded pair colour, global profile count and unary refinement witness.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

/-- A common alphabet for the actual pair prefix and its next triple rank. -/
def rankThreeAlphabet (M₂ M₃ j : ℕ) : ℕ :=
  if j = 3 then M₃ else rankTwoAlphabet M₂ j

@[simp] theorem rankThreeAlphabet_one (M₂ M₃ : ℕ) : rankThreeAlphabet M₂ M₃ 1 = 1 := by
  simp only [rankThreeAlphabet, show ¬ (1 : ℕ) = 3 by decide, ↓reduceIte,
    rankTwoAlphabet_one]

@[simp] theorem rankThreeAlphabet_two (M₂ M₃ : ℕ) : rankThreeAlphabet M₂ M₃ 2 = M₂ := by
  simp only [rankThreeAlphabet, show ¬ (2 : ℕ) = 3 by decide, ↓reduceIte,
    rankTwoAlphabet_two]

@[simp] theorem rankThreeAlphabet_three (M₂ M₃ : ℕ) : rankThreeAlphabet M₂ M₃ 3 = M₃ := by
  simp only [rankThreeAlphabet, ↓reduceIte]

/-- The future triple entry does not change any currently selected alphabet. -/
theorem rankTwoAlphabet_eq_rankThree_through_two (M₂ M₃ : ℕ) :
    ∀ j ∈ Finset.Icc 1 2, rankTwoAlphabet M₂ j = rankThreeAlphabet M₂ M₃ j := by
  intro j hj
  have hj' := Finset.mem_Icc.mp hj
  have hj3 : j ≠ 3 := by omega
  simp only [rankThreeAlphabet, hj3, ↓reduceIte]

variable {I : Type u} [Fintype I] {V : I → Type v} {M₂ : ℕ}

/-- The same actual pair labels, now typed for the requested triple alphabet. -/
def Labeling.prepareRankThree (P : Labeling V 2 (rankTwoAlphabet M₂)) (M₃ : ℕ) :
    Labeling V 2 (rankThreeAlphabet M₂ M₃) :=
  P.changeAlphabet (rankTwoAlphabet_eq_rankThree_through_two M₂ M₃)

/-- Every old face label has exactly its original value. -/
@[simp] theorem Labeling.label_prepareRankThree_val
    (P : Labeling V 2 (rankTwoAlphabet M₂)) (M₃ : ℕ)
    (X : ↥(completeFaces (I := I) 2)) (x : LocalVertices V X.val) :
    ((P.prepareRankThree M₃).label X x).val = (P.label X x).val := rfl

/-- Reading the pair label in its common finite alphabet gives literal
equality. Hence every previously constructed pair decoder is unchanged. -/
@[simp] theorem Labeling.topLabel_prepareRankThree
    (P : Labeling V 2 (rankTwoAlphabet M₂)) (M₃ : ℕ)
    (e : Face 2 I) (x : LocalVertices V e.val) :
    Fin.cast (rankThreeAlphabet_two M₂ M₃) ((P.prepareRankThree M₃).topLabel e x) =
      Fin.cast (rankTwoAlphabet_two M₂) (P.topLabel e x) := by
  apply Fin.ext
  rfl

/-- The old unary refinement into an arbitrary initial hierarchy persists. -/
theorem Labeling.prepareRankThree_unary_refines
    {P : Labeling V 2 (rankTwoAlphabet M₂)} {a : ℕ → ℕ} {R : Labeling V 1 a}
    (hP : (P.truncate (by decide : 1 ≤ 2)).Refines R) (M₃ : ℕ) :
    ((P.prepareRankThree M₃).truncate (by decide : 1 ≤ 2)).Refines R := by
  unfold Labeling.prepareRankThree
  rw [Labeling.changeAlphabet_truncate]
  exact (Labeling.changeAlphabet_refines _ _).trans hP

variable [∀ i, Fintype (V i)]

theorem BalancedProfiles.prepareRankThree {P : Labeling V 2 (rankTwoAlphabet M₂)}
    {σ : ℝ} (hP : BalancedProfiles P σ) (M₃ : ℕ) :
    BalancedProfiles (P.prepareRankThree M₃) σ :=
  hP.changeAlphabet (rankTwoAlphabet_eq_rankThree_through_two M₂ M₃)

theorem RegularCells.prepareRankThree {P : Labeling V 2 (rankTwoAlphabet M₂)}
    {q : Finset I → ℕ} {δ : ℕ → ℝ} (hP : RegularCells P q δ) (M₃ : ℕ) :
    RegularCells (P.prepareRankThree M₃) q δ :=
  hP.changeAlphabet (rankTwoAlphabet_eq_rankThree_through_two M₂ M₃)

theorem EquitableCells.prepareRankThree {P : Labeling V 2 (rankTwoAlphabet M₂)}
    (hP : EquitableCells P) (M₃ : ℕ) : EquitableCells (P.prepareRankThree M₃) :=
  hP.changeAlphabet (rankTwoAlphabet_eq_rankThree_through_two M₂ M₃)

theorem ApproxEquitableCells.prepareRankThree {P : Labeling V 2 (rankTwoAlphabet M₂)}
    {δ : ℕ → ℝ} (hP : ApproxEquitableCells P δ) (M₃ : ℕ) :
    ApproxEquitableCells (P.prepareRankThree M₃) δ :=
  hP.changeAlphabet (rankTwoAlphabet_eq_rankThree_through_two M₂ M₃)

end SingletonTransfer.Regularity.ComplexPartition
