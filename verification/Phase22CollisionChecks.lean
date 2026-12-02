module

public import SingletonTransfer.Regularity.TypeMapCollisions

/-! Kernel checks for repeated types and the uniform collision cutoff. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase22CollisionChecks

open PartiteComplex

attribute [local instance] Classical.propDecidable

-- No positions have no possible collision.
example {I : Type} {V : I → Type} [∀ i, Fintype (V i)]
    (τ : Fin 0 → I) {n : ℕ} (hn : 0 < n)
    (hcard : ∀ i, Fintype.card (V i) = n) :
    noninjectiveTypedAssignments (V := V) τ = ∅ := by
  have h := card_noninjectiveTypedAssignments_le τ hn hcard
  norm_num at h
  exact h

-- One position also has zero collision budget, for every type map.
example {I : Type} {V : I → Type} [∀ i, Fintype (V i)]
    (τ : Fin 1 → I) {n : ℕ} (hn : 0 < n)
    (hcard : ∀ i, Fintype.card (V i) = n) :
    ((noninjectiveTypedAssignments (V := V) τ).card : ℝ) ≤ 0 := by
  simpa using card_noninjectiveTypedAssignments_le τ hn hcard

-- Distinct types force distinct typed vertices without a size hypothesis.
example {J I : Type} [Fintype J] [DecidableEq J] {V : I → Type}
    [∀ i, Fintype (V i)] (τ : J → I) (hτ : Function.Injective τ) :
    noninjectiveTypedAssignments (V := V) τ = ∅ := by
  ext x
  simp only [mem_noninjectiveTypedAssignments, Finset.notMem_empty, iff_false, not_not]
  intro j k hjk
  apply hτ
  exact congrArg Sigma.fst hjk

-- Two positions of the same type have at most n bad assignments out of n^2.
example {n : ℕ} (hn : 0 < n) :
    ((noninjectiveTypedAssignments (V := fun _ : Unit => Fin n)
      (fun _ : Fin 2 => ())).card : ℝ) ≤ n := by
  simpa using card_noninjectiveTypedAssignments_le (V := fun _ : Unit => Fin n)
    (fun _ : Fin 2 => ()) hn (fun _ => Fintype.card_fin n)

-- The sharp three-position constant is choose(3,2)=3.
example {n : ℕ} (hn : 0 < n) :
    ((noninjectiveTypedAssignments (V := fun _ : Unit => Fin n)
      (fun _ : Fin 3 => ())).card : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by
  simpa using card_noninjectiveTypedAssignments_le (V := fun _ : Unit => Fin n)
    (fun _ : Fin 3 => ()) hn (fun _ => Fintype.card_fin n)

-- The entire two-element cluster admits two distinct selected vertices.
example : ∃ x : Fin 2 → Fin 2,
    Function.Injective (typedAssignment (V := fun _ : Unit => Fin 2)
      (fun _ : Fin 2 => ()) x) := by
  obtain ⟨x, _, hx⟩ := exists_injective_typedAssignment_of_density
    (V := fun _ : Unit => Fin 2) (fun _ : Fin 2 => ()) (by decide)
    (fun _ => Fintype.card_fin 2) Finset.univ (c := 1)
    (by norm_num) (by norm_num)
  exact ⟨x, hx⟩

-- The cutoff precedes arbitrary hosts, all repeated type maps and actual families.
example {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (I : Type) (V : I → Type) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) = n) → ∀ τ : Fin 5 → I,
          ∀ A : Finset (∀ j, V (τ j)), c * (n : ℝ) ^ 5 ≤ A.card →
            ∃ x ∈ A, Function.Injective (typedAssignment τ x) := by
  simpa using exists_injective_typedAssignment_bound (J := Fin 5) hc

end SingletonTransfer.Regularity.Phase22CollisionChecks
