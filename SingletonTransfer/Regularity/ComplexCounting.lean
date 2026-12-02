module

public import SingletonTransfer.Regularity.ComplexCountingStep
public import SingletonTransfer.Regularity.CountingDeletions

/-!
# Product counting for actual finite partite complexes

The pattern is any finite family of nonempty faces closed under taking
nonempty subfaces. Local relative regularity implies an actual global
count with additive error. The proof deletes a largest remaining face,
so every lower constraint needed for its regularity is still present.

The error budget is explicit. In particular, this theorem does not replace
the hierarchy-sensitive embedding lemma when a top-layer error must be
chosen independently of the lower-layer densities.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)]

/-- Actual complex counts differ from the product prediction by at most
the sum of the local lower-domain discrepancy budgets. -/
theorem card_globalDomain_approx_product_of_discrepancy
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hdisc : ∀ X ∈ H, DiscrepancyOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X)) :
    |((globalDomain R H).card : ℝ) -
      (∏ X ∈ H, d X) * (Fintype.card (∀ i, V i) : ℝ)| ≤
      ∑ X ∈ H, δ X * ((lowerDomain R X).card : ℝ) *
        (Fintype.card (LocalVertices V (Finset.univ \ X)) : ℝ) := by
  let C (S : Finset (Finset I)) : ℝ := (globalDomain R S).card
  let ε (X : Finset I) : ℝ := δ X * ((lowerDomain R X).card : ℝ) *
    (Fintype.card (LocalVertices V (Finset.univ \ X)) : ℝ)
  have hstep : ∀ S : Finset (Finset I), S ⊆ H → DownClosed S → S.Nonempty →
      ∃ X ∈ S, DownClosed (S.erase X) ∧
        |C S - d X * C (S.erase X)| ≤ ε X := by
    intro S hSH hSclosed hS
    obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image S Finset.card hS
    refine ⟨X, hX, hSclosed.erase_max X hmax, ?_⟩
    have ht := globalDomain_insert_discrepancy_le R (S.erase X)
      (⟨X, rfl⟩ : Face X.card I) (hpos X (hSH hX))
      (fun _ hY => not_subset_of_max_card_mem_erase S X hmax hY)
      (lowerDomain R X) (hSclosed.fiber_erase_subset_lowerDomain R hX)
      (hdisc X (hSH hX))
    simpa only [Finset.insert_erase hX, C, ε] using ht
  have h := Counting.approx_product_of_admissible_deletions C DownClosed H d ε
    hd hclosed hstep
  simpa only [C, ε, globalDomain_empty, Finset.card_univ] using h

/-- Relative regularity supplies each of the actual local discrepancies. -/
theorem card_globalDomain_approx_product
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hreg : ∀ X ∈ H, RegularOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X)) :
    |((globalDomain R H).card : ℝ) -
      (∏ X ∈ H, d X) * (Fintype.card (∀ i, V i) : ℝ)| ≤
      ∑ X ∈ H, δ X * ((lowerDomain R X).card : ℝ) *
        (Fintype.card (LocalVertices V (Finset.univ \ X)) : ℝ) :=
  card_globalDomain_approx_product_of_discrepancy R H d δ hpos hclosed hd
    (fun X hX => (hreg X hX).discrepancyOn (hd X hX) (hδ X hX))

/-- The full-product discrepancy bound also permits exact zero-error
layers, such as the unrestricted singleton relations. -/
theorem card_globalDomain_approx_product_full_of_discrepancy
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hdisc : ∀ X ∈ H, DiscrepancyOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X)) :
    |((globalDomain R H).card : ℝ) -
      (∏ X ∈ H, d X) * (Fintype.card (∀ i, V i) : ℝ)| ≤
      (∑ X ∈ H, δ X) * (Fintype.card (∀ i, V i) : ℝ) := by
  apply (card_globalDomain_approx_product_of_discrepancy R H d δ
    hpos hclosed hd hdisc).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro X hX
  have hc : ((lowerDomain R X).card : ℝ) ≤ Fintype.card (LocalVertices V X) := by
    exact_mod_cast Finset.card_le_univ (lowerDomain R X)
  rw [card_global_eq_mul (V := V) X, Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (hδ X hX))
    (Nat.cast_nonneg _)

/-- A simpler absolute-error form, valid also for unequal or empty clusters. -/
theorem card_globalDomain_approx_product_full
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hreg : ∀ X ∈ H, RegularOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X)) :
    |((globalDomain R H).card : ℝ) -
      (∏ X ∈ H, d X) * (Fintype.card (∀ i, V i) : ℝ)| ≤
      (∑ X ∈ H, δ X) * (Fintype.card (∀ i, V i) : ℝ) := by
  apply (card_globalDomain_approx_product R H d δ hpos hclosed hd hδ hreg).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro X hX
  have hc : ((lowerDomain R X).card : ℝ) ≤ Fintype.card (LocalVertices V X) := by
    exact_mod_cast Finset.card_le_univ (lowerDomain R X)
  rw [card_global_eq_mul (V := V) X, Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (hδ X hX))
    (Nat.cast_nonneg _)

/-- The product prediction minus the complete absolute error is a lower bound. -/
theorem card_globalDomain_lower_bound
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hreg : ∀ X ∈ H, RegularOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X)) :
    ((∏ X ∈ H, d X) - ∑ X ∈ H, δ X) *
      (Fintype.card (∀ i, V i) : ℝ) ≤ (globalDomain R H).card := by
  have h := (abs_le.mp
    (card_globalDomain_approx_product_full R H d δ hpos hclosed hd hδ hreg)).1
  nlinarith only [h]

/-- A positive product after paying the local errors yields an actual
assignment satisfying the entire complex. -/
theorem globalDomain_nonempty_of_error_lt_product [∀ i, Nonempty (V i)]
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hreg : ∀ X ∈ H, RegularOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X))
    (hgap : (∑ X ∈ H, δ X) < ∏ X ∈ H, d X) :
    (globalDomain R H).Nonempty := by
  have hlower := card_globalDomain_lower_bound R H d δ hpos hclosed hd hδ hreg
  have hN : (0 : ℝ) < Fintype.card (∀ i, V i) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hc : (0 : ℝ) < (globalDomain R H).card :=
    (mul_pos (sub_pos.mpr hgap) hN).trans_le hlower
  exact Finset.card_pos.mp (by exact_mod_cast hc)

/-- Exact discrepancy layers can also be used in the actual existence
conclusion, without imposing positive regularity errors on them. -/
theorem globalDomain_nonempty_of_discrepancy_error_lt_product [∀ i, Nonempty (V i)]
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hdisc : ∀ X ∈ H, DiscrepancyOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X))
    (hgap : (∑ X ∈ H, δ X) < ∏ X ∈ H, d X) :
    (globalDomain R H).Nonempty := by
  have h := (abs_le.mp (card_globalDomain_approx_product_full_of_discrepancy
    R H d δ hpos hclosed hd hδ hdisc)).1
  have hN : (0 : ℝ) < Fintype.card (∀ i, V i) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hg := mul_pos (sub_pos.mpr hgap) hN
  have hc : (0 : ℝ) < (globalDomain R H).card := by nlinarith only [h, hg]
  exact Finset.card_pos.mp (by exact_mod_cast hc)

/-- One common tolerance contributes the number of nonempty faces. -/
theorem card_globalDomain_approx_product_uniform
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d : Finset I → ℝ) {δ : ℝ}
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (hreg : ∀ X ∈ H, RegularOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) δ) :
    |((globalDomain R H).card : ℝ) -
      (∏ X ∈ H, d X) * (Fintype.card (∀ i, V i) : ℝ)| ≤
      (H.card : ℝ) * δ * (Fintype.card (∀ i, V i) : ℝ) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    card_globalDomain_approx_product_full R H d (fun _ => δ) hpos hclosed hd
      (fun _ _ => hδ) hreg

end SingletonTransfer.Regularity.PartiteComplex
