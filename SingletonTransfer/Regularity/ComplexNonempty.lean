module

public import SingletonTransfer.Regularity.ComplexCounting
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Nonempty lower boundaries from conditional local regularity

Only already realized lower boundaries need to satisfy the local
regularity hypothesis. A strict total error budget proves by rank induction
that every lower boundary is realized, so the unconditional counting
theorems apply. No boundary-realizability assumption is added.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

section Budgets

variable {A : Type u}

/-- Deleting constraints decreases the error sum and increases a product
of densities in the unit interval. Thus the strict counting budget is inherited. -/
theorem error_lt_product_of_subset
    {S H : Finset A} {d δ : A → ℝ} (hSH : S ⊆ H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hgap : (∑ X ∈ H, δ X) < ∏ X ∈ H, d X) :
    (∑ X ∈ S, δ X) < ∏ X ∈ S, d X := by
  have hsum : (∑ X ∈ S, δ X) ≤ ∑ X ∈ H, δ X :=
    Finset.sum_le_sum_of_subset_of_nonneg hSH (fun X hX _ => hδ X hX)
  have hprod : (∏ X ∈ H, d X) ≤ ∏ X ∈ S, d X :=
    Finset.prod_le_prod_of_subset_of_le_one₀ hSH
      (fun X hX => (hd X hX).1) (fun X hX _ => (hd X hX).2)
  exact hsum.trans_lt (hgap.trans_le hprod)

end Budgets

variable {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- Rank induction supplies every local discrepancy from the corresponding
hypothesis on nonempty lower domains. -/
theorem discrepancyOn_of_nonempty_lowerDomains
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hlocal : ∀ X ∈ H, (lowerDomain R X).Nonempty →
      DiscrepancyOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X))
    (hgap : (∑ X ∈ H, δ X) < ∏ X ∈ H, d X) :
    ∀ X ∈ H, DiscrepancyOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X) := by
  have aux : ∀ n : ℕ, ∀ X ∈ H, X.card = n →
      DiscrepancyOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X hX hn
      let S := H.filter fun Y => Y.card < n
      have hSH : S ⊆ H := Finset.filter_subset _ _
      have hSclosed : DownClosed S := by
        intro Y hY Z hZY hZ
        have hy := Finset.mem_filter.mp hY
        exact Finset.mem_filter.mpr
          ⟨hclosed Y hy.1 Z hZY hZ, (Finset.card_le_card hZY).trans_lt hy.2⟩
      have hSdisc : ∀ Y ∈ S, DiscrepancyOn (R Y) (lowerDomain R Y)
          (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I)) (d Y) (δ Y) := by
        intro Y hY
        have hy := Finset.mem_filter.mp hY
        exact ih Y.card hy.2 Y hy.1 rfl
      obtain ⟨a, ha⟩ := globalDomain_nonempty_of_discrepancy_error_lt_product
        R S d δ (fun Y hY => hpos Y (hSH hY)) hSclosed
        (fun Y hY => hd Y (hSH hY)) (fun Y hY => hδ Y (hSH hY)) hSdisc
        (error_lt_product_of_subset hSH hd hδ hgap)
      apply hlocal X hX
      refine ⟨globalRestrict a X, globalRestrict_mem_lowerDomain R S X ?_ ha⟩
      intro Y hYX hY hcard
      exact Finset.mem_filter.mpr ⟨hclosed X hX Y hYX hY, by omega⟩
  exact fun X hX => aux X.card X hX rfl

/-- Conditional local discrepancies therefore give a real global
assignment satisfying every face constraint. -/
theorem globalDomain_nonempty_of_nonempty_lowerDomains
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hlocal : ∀ X ∈ H, (lowerDomain R X).Nonempty →
      DiscrepancyOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X))
    (hgap : (∑ X ∈ H, δ X) < ∏ X ∈ H, d X) :
    (globalDomain R H).Nonempty :=
  globalDomain_nonempty_of_discrepancy_error_lt_product R H d δ hpos hclosed hd hδ
    (discrepancyOn_of_nonempty_lowerDomains R H d δ hpos hclosed hd hδ hlocal hgap) hgap

/-- Every specified face has a realized lower boundary. -/
theorem lowerDomains_nonempty_of_conditional_discrepancy
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hlocal : ∀ X ∈ H, (lowerDomain R X).Nonempty →
      DiscrepancyOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X))
    (hgap : (∑ X ∈ H, δ X) < ∏ X ∈ H, d X) :
    ∀ X ∈ H, (lowerDomain R X).Nonempty := by
  obtain ⟨a, ha⟩ := globalDomain_nonempty_of_nonempty_lowerDomains
    R H d δ hpos hclosed hd hδ hlocal hgap
  intro X hX
  exact ⟨globalRestrict a X, globalRestrict_mem_lowerDomain R H X
    (fun Y hYX hY _ => hclosed X hX Y hYX hY) ha⟩

/-- The complete product estimate remains valid when discrepancies were
initially assumed only for realized lower boundaries. -/
theorem card_globalDomain_approx_product_of_conditional_discrepancy
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hlocal : ∀ X ∈ H, (lowerDomain R X).Nonempty →
      DiscrepancyOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X))
    (hgap : (∑ X ∈ H, δ X) < ∏ X ∈ H, d X) :
    |((globalDomain R H).card : ℝ) -
      (∏ X ∈ H, d X) * (Fintype.card (∀ i, V i) : ℝ)| ≤
      (∑ X ∈ H, δ X) * (Fintype.card (∀ i, V i) : ℝ) :=
  card_globalDomain_approx_product_full_of_discrepancy R H d δ hpos hclosed hd hδ
    (discrepancyOn_of_nonempty_lowerDomains R H d δ hpos hclosed hd hδ hlocal hgap)

end SingletonTransfer.Regularity.PartiteComplex
