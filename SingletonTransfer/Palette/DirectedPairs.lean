module

public import SingletonTransfer.Palette.CompletionSampling

/-! The third-position neighborhood with its actual ordered-pair interpretation. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open TestSystem Finset

universe u
attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V]

def directedNeighbors (P : Palette 3 V) (x y : V) : Finset V :=
  univ.filter fun z => ![x,y,z] ∈ P.tuples

@[simp] theorem mem_directedNeighbors (P : Palette 3 V) (x y z : V) :
    z ∈ P.directedNeighbors x y ↔ ![x,y,z] ∈ P.tuples := by
  simp only [directedNeighbors,mem_filter,mem_univ,true_and]

omit [Fintype V] in
theorem completeTuple_pair_last (x y z : V) :
    completeTuple (2 : Fin 3) (![x,y] ∘ (finSuccAboveEquiv (2 : Fin 3)).symm) z = ![x,y,z] := by
  funext i
  fin_cases i <;> rfl

theorem directedNeighbors_eq_completionPair (P : Palette 3 V) (x y : V) :
    P.directedNeighbors x y = P.completionPairSet 2 ![x,y] := by
  ext z
  simp only [mem_directedNeighbors,completionPairSet,mem_completionSet,completeTuple_pair_last]

theorem HasMinCodegree.directedNeighbors {P : Palette 3 V} {d : ℝ}
    (hP : P.HasMinCodegree d) {x y : V} (hxy : x ≠ y) :
    d ≤ ((P.directedNeighbors x y).card : ℝ) := by
  rw [directedNeighbors_eq_completionPair]
  exact hP 2 _ (((injective_pair_iff x y).mpr hxy).comp (finSuccAboveEquiv (2 : Fin 3)).symm.injective)

end SingletonTransfer.Palette
