module

public import SingletonTransfer.Constructions.RootPalette
public import SingletonTransfer.Constructions.RootDistinctMass
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Expansion of the actual root polynomial

An allowed tuple is specified by its set of root positions and an injection from
those positions to the distinguished roots. This counts each tuple once and
keeps every possible repetition of the data color.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

variable {q k : ℕ}

/-- For the one-color complete data palette, only repeated roots are excluded. -/
theorem mem_complete_rootExtension_iff (t : Fin k → Unit ⊕ Fin q) :
    t ∈ ((complete k Unit).rootExtension q).tuples ↔ DistinctRoots t := by
  classical
  constructor
  · exact rootExtension_distinctRoots _
  · intro ht
    by_cases hr : HasRoot t
    · exact mem_rootExtension.mpr (Or.inr ⟨hr, ht⟩)
    · apply mem_rootExtension.mpr
      left
      refine ⟨fun _ => (), Finset.mem_univ _, ?_⟩
      funext i
      cases hi : t i with
      | inl x => cases x; rfl
      | inr r => exact (hr ⟨i, r, hi⟩).elim

/-- Positions occupied by roots. -/
def rootPositions (t : Fin k → Unit ⊕ Fin q) : Finset (Fin k) :=
  Finset.univ.filter (fun i => (t i).isRight)

@[simp] theorem mem_rootPositions (t : Fin k → Unit ⊕ Fin q) (i : Fin k) :
    i ∈ rootPositions t ↔ (t i).isRight := by simp [rootPositions]

/-- A set of positions, with a distinct root assigned to each one. -/
abbrev RootAssignment (k q : ℕ) := Σ s : Finset (Fin k), (s ↪ Fin q)

/-- Fill all positions outside the root assignment with the single data color. -/
def assignmentTuple (a : RootAssignment k q) (i : Fin k) : Unit ⊕ Fin q :=
  if h : i ∈ a.1 then Sum.inr (a.2 ⟨i, h⟩) else Sum.inl ()

theorem assignmentTuple_distinct (a : RootAssignment k q) :
    DistinctRoots (assignmentTuple a) := by
  intro i j r hi hj
  by_cases hia : i ∈ a.1
  · by_cases hja : j ∈ a.1
    · have hi' : a.2 ⟨i, hia⟩ = r := by simpa [assignmentTuple, hia] using hi
      have hj' : a.2 ⟨j, hja⟩ = r := by simpa [assignmentTuple, hja] using hj
      exact congrArg Subtype.val (a.2.injective (hi'.trans hj'.symm))
    · simp [assignmentTuple, hja] at hj
  · simp [assignmentTuple, hia] at hi

@[simp] theorem rootPositions_assignmentTuple (a : RootAssignment k q) :
    rootPositions (assignmentTuple a) = a.1 := by
  ext i
  rw [mem_rootPositions]
  by_cases hi : i ∈ a.1 <;> simp [assignmentTuple, hi]

/-- Read the roots from their positions in a tuple with no repeated root. -/
def tupleAssignment (t : Fin k → Unit ⊕ Fin q) (ht : DistinctRoots t) :
    RootAssignment k q :=
  ⟨rootPositions t, ⟨fun i => (t i.val).getRight ((mem_rootPositions t i.val).mp i.property),
    by
      intro i j hij
      dsimp only at hij
      apply Subtype.ext
      apply ht i.val j.val ((t i.val).getRight ((mem_rootPositions t i.val).mp i.property))
      · exact Sum.eq_right_getRight_of_isRight _
      · rw [hij]
        exact Sum.eq_right_getRight_of_isRight _⟩⟩

@[simp] theorem assignmentTuple_tupleAssignment (t : Fin k → Unit ⊕ Fin q)
    (ht : DistinctRoots t) : assignmentTuple (tupleAssignment t ht) = t := by
  funext i
  by_cases hi : i ∈ rootPositions t
  · dsimp only [assignmentTuple, tupleAssignment]
    rw [dite_eq_left hi]
    exact Sum.inr_getRight _ _
  · have hir : ¬(t i).isRight := by simpa using hi
    cases hti : t i with
    | inl x => cases x; simp [assignmentTuple, tupleAssignment, hi]
    | inr r => simp [hti] at hir

/-- This is a bijection of the actual allowed tuples with root assignments. -/
def rootAssignmentEquiv : RootAssignment k q ≃
    {t : Fin k → Unit ⊕ Fin q // DistinctRoots t} :=
  Equiv.ofBijective (fun a => ⟨assignmentTuple a, assignmentTuple_distinct a⟩) (by
    constructor
    · rintro ⟨s, f⟩ ⟨s', f'⟩ he
      have ht := congrArg Subtype.val he
      have hs : s = s' := by
        simpa using congrArg rootPositions ht
      cases hs
      congr 1
      apply Function.Embedding.ext
      intro i
      have hi := congrFun ht i.val
      simpa [assignmentTuple, i.property] using hi
    · intro t
      exact ⟨tupleAssignment t.val t.property,
        Subtype.ext (assignmentTuple_tupleAssignment t.val t.property)⟩)

/-- The weight of an assignment factors into its root product and data mass. -/
theorem prod_assignmentTuple (s : Finset (Fin k)) (f : s ↪ Fin q)
    (d : ℝ) (b : Fin q → ℝ) :
    (∏ i, Sum.elim (fun _ => d) b (assignmentTuple ⟨s, f⟩ i)) =
      (∏ i : s, b (f i)) * d ^ (k - s.card) := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ s)]
  apply congrArg₂ (fun x y : ℝ => x * y)
  · apply Finset.prod_congr (by ext i; simp)
    intro i _
    simp [assignmentTuple, i.property]
  · calc
      _ = ∏ i : {i : Fin k // i ∉ s}, d := by
        apply Finset.prod_congr rfl
        intro i _
        simp [assignmentTuple, i.property]
      _ = d ^ (k - s.card) := by simp

/-- Partition the concrete tuple sum by its exact set of root positions. -/
theorem rootPolynomial_eq_assignments (d : ℝ) (b : Fin q → ℝ) :
    rootPolynomial q k d b =
      ∑ s : Finset (Fin k), (∑ f : s ↪ Fin q, ∏ i : s, b (f i)) * d ^ (k - s.card) := by
  classical
  calc
    rootPolynomial q k d b =
        ∑ t : {t : Fin k → Unit ⊕ Fin q // DistinctRoots t},
          ∏ i, Sum.elim (fun _ => d) b (t.val i) := by
      exact Finset.sum_subtype _ (fun t => mem_complete_rootExtension_iff t) _
    _ = ∑ a : RootAssignment k q,
          ∏ i, Sum.elim (fun _ => d) b (assignmentTuple a i) :=
      (rootAssignmentEquiv.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro s _
      simp_rw [prod_assignmentTuple]
      rw [Finset.sum_mul]

/-- The exact binomial expansion, obtained by counting the root positions. -/
theorem rootPolynomial_eq_sum (d : ℝ) (b : Fin q → ℝ) :
    rootPolynomial q k d b = ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * distinctMass q j b * d ^ (k - j) := by
  classical
  rw [rootPolynomial_eq_assignments]
  simp_rw [sum_embedding_prod, Fintype.card_coe]
  calc
    _ = ∑ j ∈ Finset.range (k + 1),
        ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
          distinctMass q s.card b * d ^ (k - s.card) := by
      simpa using Finset.sum_powerset (Finset.univ : Finset (Fin k))
        (fun s => distinctMass q s.card b * d ^ (k - s.card))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simpa [nsmul_eq_mul, mul_assoc] using
        Finset.sum_powersetCard j (Finset.univ : Finset (Fin k))
          (fun n => distinctMass q n b * d ^ (k - n))

end SingletonTransfer.Palette
