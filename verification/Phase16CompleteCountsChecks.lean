module

public import SingletonTransfer.Regularity.CompleteComplexCounts

/-!
Exact layer multiplicities, ranks above the index-set size, and a complete
singleton layer with zero discrepancy error are checked on actual finite
relations. The singleton example needs no zero-error RegularOn premise.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity SingletonTransfer.Regularity.PartiteComplex
open scoped BigOperators

namespace Phase16CompleteCountsChecks

-- 1. Three pair faces contribute the density factor (1/2)^3.
example :
    (∏ X ∈ completeFaces (I := Fin 3) 2, if X.card = 2 then (1 / 2 : ℝ) else 1) =
      1 / 8 := by
  rw [prod_completeFaces_by_card_from_two 2
    (fun j => if j = 2 then (1 / 2 : ℝ) else 1) (by norm_num)]
  norm_num

-- 2. The same three faces contribute exactly three times their local error.
example (η : ℝ) :
    (∑ X ∈ completeFaces (I := Fin 3) 2, if X.card = 2 then η else 0) = 3 * η := by
  rw [sum_completeFaces_by_card_from_two 2
    (fun j => if j = 2 then η else 0) (by norm_num)]
  norm_num

-- 3. A requested rank above the number of indices adds no fictitious faces.
example (d : ℕ → ℝ) :
    (∏ X ∈ completeFaces (I := Fin 2) 3, d X.card) = d 1 ^ 2 * d 2 := by
  rw [prod_completeFaces_by_card]
  have hI : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hI]
  norm_num

def fullRelation (X : Finset (Fin 2)) :
    Finset (LocalVertices (fun _ : Fin 2 => Fin 3) X) := Finset.univ

local instance : DecidableEq (Fin 2) := fun a b => Classical.propDecidable (a = b)

-- 4. Full singleton relations retain all nine actual assignments exactly.
example : (LocalVertices.globalDomain fullRelation (completeFaces 1)).card = 9 := by
  have h := card_completeDomain_approx_product_from_two_of_discrepancy
    fullRelation 1 (fun _ => 1) (fun _ => 0) (by intro X _; ext a; simp [fullRelation])
    (by intro j hj; simp at hj) (by intro j hj; simp at hj)
    (by intro X hX hXs; omega)
  norm_num [Fintype.card_pi, Fin.prod_univ_two] at h
  exact_mod_cast (sub_eq_zero.mp h)

end Phase16CompleteCountsChecks
