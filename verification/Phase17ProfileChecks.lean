module

public import SingletonTransfer.Regularity.ComplexProfileRestriction
public import SingletonTransfer.Regularity.ComplexBoundaryCells

/-!
Finite kernel checks for independent multilayer profiles, unequal actual
fiber masses, coherent profile domains, unrealized labels, restriction,
empty clusters, and exact decomposition of a prescribed assignment set.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.ComplexPartition
open SingletonTransfer.Regularity.PartiteComplex

namespace Phase17ProfileChecks

attribute [local instance] Classical.propDecidable

local instance : DecidableEq (Fin 2) := fun x y => Classical.propDecidable (x = y)
local instance : DecidableEq (Fin 3) := fun x y => Classical.propDecidable (x = y)

def alphabet (j : ℕ) : ℕ := if j = 1 then 1 else 2

theorem alphabet_pos (j : ℕ) : 0 < alphabet j := by
  by_cases hj : j = 1 <;> simp [alphabet, hj]

def zeroProfile : Profile (Fin 2) 2 alphabet :=
  fun Y => ⟨0, alphabet_pos Y.val.card⟩

def allZero : Fin 2 → Fin 2 := fun _ => 0

/-- The pair label is zero exactly when both selected vertices are zero. -/
def labels : Labeling (fun _ : Fin 2 => Fin 2) 2 alphabet where
  label Y x := if hY : Y.val.card = 1 then ⟨0, alphabet_pos Y.val.card⟩
    else if ∀ i, x i = 0 then ⟨0, alphabet_pos Y.val.card⟩
      else ⟨1, by simp [alphabet, hY]⟩

def whole : ↥(completeFaces (I := Fin 2) 2) := ⟨Finset.univ, by simp⟩

theorem zero_fiber : fiber labels zeroProfile = {allZero} := by
  ext x
  rw [mem_fiber, Finset.mem_singleton]
  constructor
  · intro hx
    have h := congrArg Fin.val (congrFun hx whole)
    have hzero : ∀ i : (Finset.univ : Finset (Fin 2)), x i.val = 0 := by
      by_contra hn
      have hn' : ¬ (x 0 = 0 ∧ x 1 = 0) := by simpa using hn
      simp [ofAssignment, labels, zeroProfile, whole,
        LocalVertices.globalRestrict, hn'] at h
    funext i
    exact hzero ⟨i, Finset.mem_univ i⟩
  · intro hx
    subst x
    funext Y
    apply Fin.ext
    by_cases hY : Y.val.card = 1 <;>
      simp [ofAssignment, labels, zeroProfile, allZero,
        LocalVertices.globalRestrict, hY]

-- 1. Three independent pair labels give exactly eight complete profiles.
example : Fintype.card (Profile (Fin 3) 2 alphabet) = 8 := by
  rw [card_profile_from_two (Fin 3) 2 alphabet (by simp [alphabet])]
  norm_num [alphabet]

-- 2. The actual two-by-two space has profile masses one and three, not equal masses.
example : (fiber labels zeroProfile).card = 1 ∧
    (∑ p ∈ (Finset.univ : Finset (Profile (Fin 2) 2 alphabet)).erase zeroProfile,
      (fiber labels p).card) = 3 := by
  have hz : (fiber labels zeroProfile).card = 1 := by rw [zero_fiber]; simp
  have hsum : (∑ p : Profile (Fin 2) 2 alphabet, (fiber labels p).card) = 4 := by
    rw [sum_card_fiber]
    decide
  have h := Finset.sum_erase_add (Finset.univ : Finset (Profile (Fin 2) 2 alphabet))
    (fun p => (fiber labels p).card) (Finset.mem_univ zeroProfile)
  rw [hz, hsum] at h
  exact ⟨hz, by omega⟩

-- 3. The real coherent complete complex has exactly the same singleton fiber.
example : (∀ X, relation labels zeroProfile X ⊆
    lowerDomain (relation labels zeroProfile) X) ∧
    (LocalVertices.globalDomain (relation labels zeroProfile) (completeFaces 2)).card = 1 := by
  refine ⟨relation_coherent labels zeroProfile, ?_⟩
  rw [← fiber_eq_globalDomain, zero_fiber]
  simp

def constantLabels : Labeling (fun _ : Fin 2 => Fin 2) 2 alphabet where
  label Y _ := zeroProfile Y

-- 4. Independent profiles may be unrealized even though all alphabets are positive.
example : fiber constantLabels (ofAssignment labels (fun _ => 1)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := congrArg Fin.val (congrFun ((mem_fiber _ _ x).mp hx) whole)
  simp [ofAssignment, constantLabels, labels, whole, zeroProfile,
    LocalVertices.globalRestrict] at h

-- 5. Restriction to one cluster gives exactly its two real vertices.
def first : Finset (Fin 2) := {0}

example : (fiber (labels.restrict first)
    (restrictProfile zeroProfile first)).card = 2 := by
  rw [fiber_restrict_eq_relation labels zeroProfile first,
    relation_singleton_eq_univ labels zeroProfile
    (by simp [alphabet]) (by simp [first]), Finset.card_univ]
  simp [Fintype.card_pi, first]

def emptyLabels : Labeling (fun _ : Fin 2 => Fin 0) 2 alphabet where
  label Y _ := zeroProfile Y

-- 6. Empty clusters give zero total actual mass without removing profiles.
example : Fintype.card (Profile (Fin 2) 2 alphabet) = 2 ∧
    (∑ p : Profile (Fin 2) 2 alphabet, (fiber emptyLabels p).card) = 0 := by
  constructor
  · rw [card_profile_from_two (Fin 2) 2 alphabet (by simp [alphabet])]
    norm_num [alphabet]
  · rw [sum_card_fiber]
    simp

def diagonal : Finset (Fin 2 → Fin 2) := {allZero, fun _ => 1}

-- 7. A prescribed actual set is counted once across the same complete profiles.
example : (∑ p : Profile (Fin 2) 2 alphabet, (diagonal ∩ fiber labels p).card) = 2 := by
  rw [sum_card_inter_fiber]
  have hne : allZero ≠ fun _ : Fin 2 => (1 : Fin 2) := by
    intro h
    have hzero := congrFun h 0
    norm_num [allZero] at hzero
  simp [diagonal, hne]

theorem whole_lower : lowerDomain (relation labels zeroProfile) whole.val = Finset.univ := by
  ext x
  simp only [mem_lowerDomain, Finset.mem_univ, iff_true]
  intro Y _ hY hYX
  have hcard : Y.card = 1 := by
    have hwhole : whole.val.card = 2 := by simp [whole]
    omega
  rw [relation_singleton_eq_univ labels zeroProfile (by simp [alphabet]) hcard]
  exact Finset.mem_univ _

def pairZero : Fin (alphabet whole.val.card) := ⟨0, alphabet_pos _⟩
def pairOne : Fin (alphabet whole.val.card) := ⟨1, by simp [alphabet, whole]⟩

-- 8. Updating the pair label partitions the same actual four-point lower domain.
example : Disjoint (relation labels (Function.update zeroProfile whole pairZero) whole.val)
    (relation labels (Function.update zeroProfile whole pairOne) whole.val) ∧
    Finset.univ.biUnion (fun c : Fin (alphabet whole.val.card) =>
      relation labels (Function.update zeroProfile whole c) whole.val) = Finset.univ := by
  constructor
  · apply relation_update_disjoint
    intro h
    have hv := congrArg Fin.val h
    norm_num [pairZero, pairOne] at hv
  · rw [biUnion_relation_update, whole_lower]

theorem pair_cells_nonempty (c : Fin (alphabet whole.val.card)) :
    (relation labels (Function.update zeroProfile whole c) whole.val).Nonempty := by
  rw [relation_update_eq_filter, whole_lower]
  by_cases hc : c.val = 0
  · refine ⟨fun _ => 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    apply Fin.ext
    simpa [labels, whole] using hc.symm
  · have hlt := c.isLt
    have hc1 : c.val = 1 := by
      have hn : alphabet whole.val.card = 2 := by simp [alphabet, whole]
      omega
    refine ⟨fun _ => 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    apply Fin.ext
    simpa [labels, whole] using hc1.symm

-- 9. These are exactly two distinct, nonempty actual cells above that boundary.
example : (∀ c : Fin (alphabet whole.val.card),
    (relation labels (Function.update zeroProfile whole c) whole.val).Nonempty) ∧
    (Finset.univ.image (fun c : Fin (alphabet whole.val.card) =>
      relation labels (Function.update zeroProfile whole c) whole.val)).card = 2 := by
  refine ⟨pair_cells_nonempty, ?_⟩
  rw [Finset.card_image_of_injective _
    (relation_update_injective labels zeroProfile whole pair_cells_nonempty)]
  rw [Finset.card_univ, Fintype.card_fin]
  simp [alphabet, whole]

end Phase17ProfileChecks
