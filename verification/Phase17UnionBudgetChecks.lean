module

public import SingletonTransfer.Regularity.CliqueRegularityConversion
public import SingletonTransfer.Regularity.LowerErrorBudget

@[expose] public section

namespace Phase17UnionBudgetChecks

open SingletonTransfer SingletonTransfer.Regularity
open scoped BigOperators

def overlapA : Finset (Fin 3) := {0, 2}
def overlapB : Finset (Fin 3) := {1, 2}
def overlapC : Finset (Fin 3) := {2}
def overlapEdges : Finset (Fin 3) := {0, 1}
def overlapTests (B : Finset (Fin 3)) : Prop :=
  B = overlapA ∨ B = overlapB ∨ B = overlapC

private theorem overlap_inter (A B : Finset (Fin 3))
    (hA : overlapTests A) (hB : overlapTests B) : overlapTests (A ∩ B) := by
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
    unfold overlapTests <;> decide

private theorem overlap_discrepancy :
    DiscrepancyOn overlapEdges Finset.univ overlapTests (1 / 3) (1 / 9) := by
  intro B hB _
  rcases hB with rfl | rfl | rfl <;>
    norm_num [discrepancy, overlapEdges, overlapA, overlapB, overlapC]

-- 1. The factor 2^2-1 is attained: the overlap has discrepancy of opposite sign.
example :
    |discrepancy overlapEdges (overlapA ∪ overlapB) (1 / 3)| ≤
        ((2 : ℝ) ^ 2 - 1) * (1 / 9) * 3 ∧
      |discrepancy overlapEdges (overlapA ∪ overlapB) (1 / 3)| = 1 := by
  let A : Bool → Finset (Fin 3) := fun b => if b then overlapB else overlapA
  have hA : ∀ b ∈ ({false, true} : Finset Bool), overlapTests (A b) := by
    intro b _
    cases b <;> simp [A, overlapTests]
  have h := overlap_discrepancy.biUnion_bound overlap_inter {false, true} A
    hA (fun _ _ => Finset.subset_univ _)
  constructor
  · simpa only [A, Bool.false_eq_true, ↓reduceIte, Finset.biUnion_insert,
      Finset.singleton_biUnion, Finset.card_pair (by decide : false ≠ true),
      Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using h
  · norm_num [discrepancy, overlapEdges, overlapA, overlapB]

-- 2. A union of zero tests has exactly zero discrepancy budget.
example : DiscrepancyOn overlapEdges Finset.univ
    (IsTestUnion overlapTests 0) (1 / 3) 0 := by
  simpa using overlap_discrepancy.testUnion overlap_inter 0

def emptyGraph (k : ℕ) (X : Type) : KGraph k X where
  edges := ∅
  uniform := by simp

def fullLower : KGraph 1 (Fin 3) where
  edges := (Finset.univ : Finset (Fin 3)).powersetCard 1
  uniform := fun _ he => (Finset.mem_powersetCard.mp he).2

-- 3. The conversion produces actual unordered host clique regularity.
example : (emptyGraph 2 (Fin 3)).CliqueRegular fullLower 2 0 (1 / 4) := by
  have h : (emptyGraph 2 (Fin 3)).CliqueRegular fullLower 1 0 (1 / 64) := by
    intro B _ _ _
    norm_num [relativeDensity, emptyGraph]
  have hL : (fullLower.cliqueGraph 2).edges.Nonempty := by
    refine ⟨{0, 1}, KGraph.mem_cliqueGraph.mpr ⟨by decide, ?_⟩⟩
    intro s _ hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩
  exact h.of_one 2 (by norm_num) (by norm_num) hL (by norm_num) (by norm_num)

-- 4. Empty ambient sets show why nonemptiness remains in the conversion.
example : (emptyGraph 2 (Fin 3)).CliqueDiscrepancy (emptyGraph 1 (Fin 3)) 1 1 0 ∧
    ¬ (emptyGraph 2 (Fin 3)).CliqueRegular (emptyGraph 1 (Fin 3)) 3 1 (1 / 2) := by
  have hL : ((emptyGraph 1 (Fin 3)).cliqueGraph 2).edges = ∅ := by decide
  constructor
  · intro B _ hB
    have he : B = ∅ := Finset.subset_empty.mp (hL ▸ hB)
    simp [he, discrepancy]
  · rw [KGraph.cliqueRegular_empty_iff _ _ _ _ _ hL]
    norm_num

abbrev clusters (_ : Fin 2) := Fin 2
def twoFace : Face 2 (Fin 2) := ⟨Finset.univ, by decide⟩

-- 5. Native finite face assignments admit the same one-to-three-test conversion.
example : RegularOn ∅ (Finset.univ : Finset (LocalVertices clusters twoFace.val))
    (FacePartition.FaceTest 3 twoFace) 0 (1 / 2) := by
  have h : RegularOn ∅ (Finset.univ : Finset (LocalVertices clusters twoFace.val))
      (FacePartition.FaceTest 1 twoFace) 0 (1 / 32) := by
    intro B _ _ _
    norm_num [relativeDensity]
  have hD : instDecidableEqFin 2 =
      (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  rw [hD] at h ⊢
  let : DecidableEq (Fin 2) := fun x y => Classical.propDecidable (x = y)
  exact FacePartition.regularOn_faceTest_of_one (by decide) twoFace h 3
    (by norm_num) (by norm_num) ⟨fun _ => 0, Finset.mem_univ _⟩
    (by norm_num) (by norm_num)

-- 6. The local clique-union endpoint also uses actual assignments.
example (S : ∀ X : Face 1 (Fin 2), Finset (LocalVertices clusters X.val)) :
    RegularOn ∅ (Finset.univ : Finset (LocalVertices clusters (Finset.univ : Finset (Fin 2))))
      (LocalVertices.IsCliqueUnion S Finset.univ 3) 0 (1 / 2) := by
  have h : RegularOn ∅
      (Finset.univ : Finset (LocalVertices clusters (Finset.univ : Finset (Fin 2))))
      (LocalVertices.IsCliqueUnion S Finset.univ 1) 0 (1 / 32) := by
    intro B _ _ _
    norm_num [relativeDensity]
  have hD : instDecidableEqFin 2 =
      (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  rw [hD] at h ⊢
  let : DecidableEq (Fin 2) := fun x y => Classical.propDecidable (x = y)
  exact LocalVertices.regularOn_cliqueUnion_of_one S Finset.univ h 3
    (by norm_num) (by norm_num) ⟨fun _ => 0, Finset.mem_univ _⟩
    (by norm_num) (by norm_num)

-- 7. Empty lower-layer families still have a positive chosen tolerance.
example : 0 < lowerErrorBudget (J := Fin 0) 5 (fun _ => 1) ∧
    countingErrorBudget (J := Fin 0) (fun _ => 1) 2 (1 / 2) = 1 / 4 := by
  constructor
  · exact lowerErrorBudget_pos _ _ (fun _ => by norm_num)
  · norm_num [countingErrorBudget]

-- 8. A nonmonotone positive schedule has a valid positive finite lower envelope.
example :
    let f : (Fin 1 → ℕ) → ℝ := fun a => if a 0 = 1 then 1 / 8 else 1
    0 < lowerErrorEnvelope f 2 ∧ lowerErrorEnvelope f 2 ≤ 1 / 8 ∧
      f (fun _ => 1) < f (fun _ => 2) := by
  dsimp only
  let f : (Fin 1 → ℕ) → ℝ := fun a => if a 0 = 1 then 1 / 8 else 1
  have hf : ∀ a, 0 < f a := by
    intro a
    by_cases h : a 0 = 1 <;> norm_num [f, h]
  refine ⟨lowerErrorEnvelope_pos f hf 2, ?_, ?_⟩
  · simpa only [f, ite_true] using lowerErrorEnvelope_le f (fun _ => 1)
      (s := 2) (fun _ => by decide)
  · norm_num [f]

def weights (j : Fin 2) : ℕ := if j = 0 then 3 else 1

-- 9. Unequal layer multiplicities satisfy the counting and square budgets together.
example :
    let δ : Fin 2 → ℝ := fun _ => countingErrorBudget weights 8 (1 / 4)
    0 < lowerErrorBudget 3 δ ∧
      (∑ j, (weights j : ℝ) * δ j) ≤ (1 / 4 : ℝ) / 8 ∧
      (∀ j, (2 : ℝ) ^ 3 * lowerErrorBudget 3 δ ≤ δ j ^ 2) := by
  dsimp only
  have hδ : ∀ j : Fin 2, 0 < countingErrorBudget weights 8 (1 / 4) :=
    fun _ => countingErrorBudget_pos weights (by norm_num) (by norm_num)
  exact ⟨lowerErrorBudget_pos 3 _ hδ,
    sum_countingErrorBudget_le weights (by norm_num) (by norm_num),
    fun j => lowerErrorBudget_square_le 3 _ j⟩

end Phase17UnionBudgetChecks
