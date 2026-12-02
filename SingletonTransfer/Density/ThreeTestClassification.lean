module

public import SingletonTransfer.Density.TestPermutation

/-!
# The nine three-coordinate test types

Empty tests and nonmaximal tests are removed before classifying the
remaining antichain up to a coordinate permutation.  The finite search
has only 256 possible input systems and nine representatives.
-/

@[expose] public section

namespace SingletonTransfer.TestSystem

inductive ThreeType where
  | empty
  | oneVertex
  | twoVertices
  | allVertices
  | onePair
  | vertexPair
  | cherry
  | allPairs
  | full
  deriving DecidableEq, Repr

def ThreeType.representative : ThreeType → TestSystem 3
  | .empty => ∅
  | .oneVertex => {{0}}
  | .twoVertices => {{0}, {1}}
  | .allVertices => {{0}, {1}, {2}}
  | .onePair => {{0, 1}}
  | .vertexPair => {{0}, {1, 2}}
  | .cherry => {{0, 1}, {0, 2}}
  | .allPairs => {{0, 1}, {0, 2}, {1, 2}}
  | .full => {{0, 1, 2}}

def normalizedThree (S : TestSystem 3) : TestSystem 3 :=
  maximal (S.erase ∅)

def classifyThree (S : TestSystem 3) : ThreeType :=
  let N := normalizedThree S
  if N = ∅ then .empty
  else if {0, 1, 2} ∈ N then .full
  else if N.card = 1 then
    if ∃ U ∈ N, U.card = 1 then .oneVertex else .onePair
  else if N.card = 2 then
    if ∃ U ∈ N, U.card = 1 then
      if ∀ U ∈ N, U.card = 1 then .twoVertices else .vertexPair
    else .cherry
  else
    if ∃ U ∈ N, U.card = 1 then .allVertices else .allPairs

def threePermutation : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2),
    (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

theorem exists_three_type_indexed_permutation (S : TestSystem 3) :
    ∃ p : Fin 6,
      normalizedThree S = (classifyThree S).representative.permute (threePermutation p) := by
  revert S
  decide +kernel

theorem exists_three_type_permutation (S : TestSystem 3) :
    ∃ σ : Equiv.Perm (Fin 3),
      normalizedThree S = (classifyThree S).representative.permute σ := by
  obtain ⟨p, hp⟩ := exists_three_type_indexed_permutation S
  exact ⟨threePermutation p, hp⟩

end SingletonTransfer.TestSystem

namespace SingletonTransfer.TestDensity

universe u v
variable {ι : Type u} {C : ι → Type v}

theorem density_eq_threeRepresentative (F : ∀ i, KGraph 3 (C i)) (S : TestSystem 3) :
    density F S = density F (TestSystem.classifyThree S).representative := by
  obtain ⟨σ, hσ⟩ := TestSystem.exists_three_type_permutation S
  calc
    density F S = density F (S.erase ∅) := density_eq_erase_empty F S
    _ = density F (TestSystem.normalizedThree S) := density_eq_maximal F (S.erase ∅)
    _ = density F ((TestSystem.classifyThree S).representative.permute σ) := congrArg _ hσ
    _ = density F (TestSystem.classifyThree S).representative :=
      (density_eq_permute F _ σ).symm

end SingletonTransfer.TestDensity
