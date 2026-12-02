module

public import SingletonTransfer.Regularity.CompleteComplexFaces
public import SingletonTransfer.Regularity.ComplexCountingTests

/-!
# Complete-complex counts and relative error bounds

The count of actual assignments is compared with the product of the layer
densities, with their exact binomial exponents. Paying a total local error
at most `ε` times this density product gives the usual `(1 ± ε)` bounds.
Thus relative counting requires an error budget measured against the
whole density product; no density-independent top-layer error is asserted.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

/-- An absolute count estimate yields relative bounds when its error
budget is small compared with the density product. -/
theorem relative_bounds_of_abs_budget {a p e N ε : ℝ} (hN : 0 ≤ N)
    (hcount : |a - p * N| ≤ e * N) (hbudget : e ≤ ε * p) :
    (1 - ε) * p * N ≤ a ∧ a ≤ (1 + ε) * p * N := by
  have h := abs_le.mp (hcount.trans (mul_le_mul_of_nonneg_right hbudget hN))
  constructor <;> nlinarith only [h.1, h.2]

variable {I : Type u} [LinearOrder I] [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)]

/-- Relative upper and lower bounds for an arbitrary actual complex. -/
theorem card_globalDomain_relative_bounds
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ) (ε : ℝ)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hreg : ∀ X ∈ H, RegularOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X))
    (hbudget : (∑ X ∈ H, δ X) ≤ ε * ∏ X ∈ H, d X) :
    (1 - ε) * (∏ X ∈ H, d X) * (Fintype.card (∀ i, V i) : ℝ) ≤
        (globalDomain R H).card ∧
      ((globalDomain R H).card : ℝ) ≤
        (1 + ε) * (∏ X ∈ H, d X) * (Fintype.card (∀ i, V i) : ℝ) :=
  relative_bounds_of_abs_budget (Nat.cast_nonneg _)
    (card_globalDomain_approx_product_full R H d δ hpos hclosed hd hδ hreg) hbudget

/-- Complete-complex counting, with exact multiplicities for every layer. -/
theorem card_completeDomain_approx_product
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (s : ℕ) (d δ : ℕ → ℝ)
    (hd : ∀ j ∈ Finset.Icc 1 s, d j ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ j ∈ Finset.Icc 1 s, 0 ≤ δ j)
    (hreg : ∀ X : Finset I, 0 < X.card → X.card ≤ s →
      RegularOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X.card) (δ X.card)) :
    |((globalDomain R (completeFaces s)).card : ℝ) -
        (∏ j ∈ Finset.Icc 1 s, d j ^ (Fintype.card I).choose j) *
          (Fintype.card (∀ i, V i) : ℝ)| ≤
      (∑ j ∈ Finset.Icc 1 s, ((Fintype.card I).choose j : ℝ) * δ j) *
        (Fintype.card (∀ i, V i) : ℝ) := by
  have h := card_globalDomain_approx_product_full R (completeFaces s)
    (fun X => d X.card) (fun X => δ X.card) (completeFaces_positive s)
    (completeFaces_downClosed s)
    (fun X hX => hd X.card (Finset.mem_Icc.mpr ((mem_completeFaces s X).mp hX)))
    (fun X hX => hδ X.card (Finset.mem_Icc.mpr ((mem_completeFaces s X).mp hX)))
    (fun X hX => hreg X ((mem_completeFaces s X).mp hX).1
      ((mem_completeFaces s X).mp hX).2)
  rw [prod_completeFaces_by_card, sum_completeFaces_by_card] at h
  exact h

/-- Explicit additive upper and lower bounds for a complete complex. -/
theorem card_completeDomain_bounds
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (s : ℕ) (d δ : ℕ → ℝ)
    (hd : ∀ j ∈ Finset.Icc 1 s, d j ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ j ∈ Finset.Icc 1 s, 0 ≤ δ j)
    (hreg : ∀ X : Finset I, 0 < X.card → X.card ≤ s →
      RegularOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X.card) (δ X.card)) :
    ((∏ j ∈ Finset.Icc 1 s, d j ^ (Fintype.card I).choose j) -
        ∑ j ∈ Finset.Icc 1 s, ((Fintype.card I).choose j : ℝ) * δ j) *
          (Fintype.card (∀ i, V i) : ℝ) ≤ (globalDomain R (completeFaces s)).card ∧
      ((globalDomain R (completeFaces s)).card : ℝ) ≤
        ((∏ j ∈ Finset.Icc 1 s, d j ^ (Fintype.card I).choose j) +
          ∑ j ∈ Finset.Icc 1 s, ((Fintype.card I).choose j : ℝ) * δ j) *
            (Fintype.card (∀ i, V i) : ℝ) := by
  have h := abs_le.mp (card_completeDomain_approx_product R s d δ hd hδ hreg)
  constructor <;> nlinarith only [h.1, h.2]

/-- Relative complete-complex bounds from a budget against the full
product of the prescribed layer densities. -/
theorem card_completeDomain_relative_bounds
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (s : ℕ) (d δ : ℕ → ℝ) (ε : ℝ)
    (hd : ∀ j ∈ Finset.Icc 1 s, d j ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ j ∈ Finset.Icc 1 s, 0 ≤ δ j)
    (hreg : ∀ X : Finset I, 0 < X.card → X.card ≤ s →
      RegularOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X.card) (δ X.card))
    (hbudget : (∑ j ∈ Finset.Icc 1 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      ε * ∏ j ∈ Finset.Icc 1 s, d j ^ (Fintype.card I).choose j) :
    (1 - ε) * (∏ j ∈ Finset.Icc 1 s, d j ^ (Fintype.card I).choose j) *
        (Fintype.card (∀ i, V i) : ℝ) ≤ (globalDomain R (completeFaces s)).card ∧
      ((globalDomain R (completeFaces s)).card : ℝ) ≤
        (1 + ε) * (∏ j ∈ Finset.Icc 1 s, d j ^ (Fintype.card I).choose j) *
          (Fintype.card (∀ i, V i) : ℝ) :=
  relative_bounds_of_abs_budget (Nat.cast_nonneg _)
    (card_completeDomain_approx_product R s d δ hd hδ hreg) hbudget

/-- A strict error budget gives an actual assignment in the complete
complex whenever all clusters are nonempty. -/
theorem completeDomain_nonempty_of_error_lt_product [∀ i, Nonempty (V i)]
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (s : ℕ) (d δ : ℕ → ℝ)
    (hd : ∀ j ∈ Finset.Icc 1 s, d j ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ j ∈ Finset.Icc 1 s, 0 ≤ δ j)
    (hreg : ∀ X : Finset I, 0 < X.card → X.card ≤ s →
      RegularOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X.card) (δ X.card))
    (hgap : (∑ j ∈ Finset.Icc 1 s, ((Fintype.card I).choose j : ℝ) * δ j) <
      ∏ j ∈ Finset.Icc 1 s, d j ^ (Fintype.card I).choose j) :
    (globalDomain R (completeFaces s)).Nonempty := by
  have h := card_completeDomain_bounds R s d δ hd hδ hreg
  have hN : (0 : ℝ) < Fintype.card (∀ i, V i) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (0 : ℝ) < (globalDomain R (completeFaces s)).card :=
    (mul_pos (sub_pos.mpr hgap) hN).trans_le h.1
  exact Finset.card_pos.mp (by exact_mod_cast hc)

/-- The complete-complex estimate from discrepancies also permits exact
zero-error layers. -/
theorem card_completeDomain_approx_product_of_discrepancy
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (s : ℕ) (d δ : ℕ → ℝ)
    (hd : ∀ j ∈ Finset.Icc 1 s, d j ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ j ∈ Finset.Icc 1 s, 0 ≤ δ j)
    (hdisc : ∀ X : Finset I, 0 < X.card → X.card ≤ s →
      DiscrepancyOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X.card) (δ X.card)) :
    |((globalDomain R (completeFaces s)).card : ℝ) -
        (∏ j ∈ Finset.Icc 1 s, d j ^ (Fintype.card I).choose j) *
          (Fintype.card (∀ i, V i) : ℝ)| ≤
      (∑ j ∈ Finset.Icc 1 s, ((Fintype.card I).choose j : ℝ) * δ j) *
        (Fintype.card (∀ i, V i) : ℝ) := by
  have h := card_globalDomain_approx_product_full_of_discrepancy R (completeFaces s)
    (fun X => d X.card) (fun X => δ X.card) (completeFaces_positive s)
    (completeFaces_downClosed s)
    (fun X hX => hd X.card (Finset.mem_Icc.mpr ((mem_completeFaces s X).mp hX)))
    (fun X hX => hδ X.card (Finset.mem_Icc.mpr ((mem_completeFaces s X).mp hX)))
    (fun X hX => hdisc X ((mem_completeFaces s X).mp hX).1
      ((mem_completeFaces s X).mp hX).2)
  rw [prod_completeFaces_by_card, sum_completeFaces_by_card] at h
  exact h

/-- Relative bounds for complete complexes with exact discrepancy layers. -/
theorem card_completeDomain_relative_bounds_of_discrepancy
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (s : ℕ) (d δ : ℕ → ℝ) (ε : ℝ)
    (hd : ∀ j ∈ Finset.Icc 1 s, d j ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ j ∈ Finset.Icc 1 s, 0 ≤ δ j)
    (hdisc : ∀ X : Finset I, 0 < X.card → X.card ≤ s →
      DiscrepancyOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X.card) (δ X.card))
    (hbudget : (∑ j ∈ Finset.Icc 1 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      ε * ∏ j ∈ Finset.Icc 1 s, d j ^ (Fintype.card I).choose j) :
    (1 - ε) * (∏ j ∈ Finset.Icc 1 s, d j ^ (Fintype.card I).choose j) *
        (Fintype.card (∀ i, V i) : ℝ) ≤ (globalDomain R (completeFaces s)).card ∧
      ((globalDomain R (completeFaces s)).card : ℝ) ≤
        (1 + ε) * (∏ j ∈ Finset.Icc 1 s, d j ^ (Fintype.card I).choose j) *
          (Fintype.card (∀ i, V i) : ℝ) :=
  relative_bounds_of_abs_budget (Nat.cast_nonneg _)
    (card_completeDomain_approx_product_of_discrepancy R s d δ hd hδ hdisc) hbudget

/-- A positive density product after paying the discrepancy budget yields
an actual point of the complete complex. -/
theorem completeDomain_nonempty_of_discrepancy_error_lt_product [∀ i, Nonempty (V i)]
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (s : ℕ) (d δ : ℕ → ℝ)
    (hd : ∀ j ∈ Finset.Icc 1 s, d j ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ j ∈ Finset.Icc 1 s, 0 ≤ δ j)
    (hdisc : ∀ X : Finset I, 0 < X.card → X.card ≤ s →
      DiscrepancyOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X.card) (δ X.card))
    (hgap : (∑ j ∈ Finset.Icc 1 s, ((Fintype.card I).choose j : ℝ) * δ j) <
      ∏ j ∈ Finset.Icc 1 s, d j ^ (Fintype.card I).choose j) :
    (globalDomain R (completeFaces s)).Nonempty := by
  apply globalDomain_nonempty_of_discrepancy_error_lt_product R (completeFaces s)
    (fun X => d X.card) (fun X => δ X.card) (completeFaces_positive s)
    (completeFaces_downClosed s)
    (fun X hX => hd X.card (Finset.mem_Icc.mpr ((mem_completeFaces s X).mp hX)))
    (fun X hX => hδ X.card (Finset.mem_Icc.mpr ((mem_completeFaces s X).mp hX)))
    (fun X hX => hdisc X ((mem_completeFaces s X).mp hX).1
      ((mem_completeFaces s X).mp hX).2)
  rwa [prod_completeFaces_by_card, sum_completeFaces_by_card]

/-- With full singleton relations, the count and error products start at
rank two. The singleton layer is proved exact, without a zero-error
relative-regularity assumption. -/
theorem card_completeDomain_approx_product_from_two_of_discrepancy
    (R : ∀ X : Finset I, Finset (LocalVertices V X)) (s : ℕ) (d δ : ℕ → ℝ)
    (hsingle : ∀ X : Finset I, X.card = 1 → R X = Finset.univ)
    (hd : ∀ j ∈ Finset.Icc 2 s, d j ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j)
    (hdisc : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s →
      DiscrepancyOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X.card) (δ X.card)) :
    |((globalDomain R (completeFaces s)).card : ℝ) -
        (∏ j ∈ Finset.Icc 2 s, d j ^ (Fintype.card I).choose j) *
          (Fintype.card (∀ i, V i) : ℝ)| ≤
      (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) *
        (Fintype.card (∀ i, V i) : ℝ) := by
  let d' (j : ℕ) : ℝ := if j = 1 then 1 else d j
  let δ' (j : ℕ) : ℝ := if j = 1 then 0 else δ j
  have hd' : ∀ j ∈ Finset.Icc 1 s, d' j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j hj
    by_cases hj1 : j = 1
    · simp [d', hj1]
    · simpa only [d', ite_eq_right hj1] using hd j (by
        simp only [Finset.mem_Icc] at hj ⊢
        omega)
  have hδ' : ∀ j ∈ Finset.Icc 1 s, 0 ≤ δ' j := by
    intro j hj
    by_cases hj1 : j = 1
    · simp [δ', hj1]
    · simpa only [δ', ite_eq_right hj1] using hδ j (by
        simp only [Finset.mem_Icc] at hj ⊢
        omega)
  have hdisc' : ∀ X : Finset I, 0 < X.card → X.card ≤ s →
      DiscrepancyOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d' X.card) (δ' X.card) := by
    intro X hX hXs
    by_cases hX1 : X.card = 1
    · rw [hsingle X hX1, lowerDomain_eq_univ_of_card_le_one R (by omega)]
      simp only [d', δ', hX1, ite_eq_left rfl]
      intro B _ _
      simp [discrepancy]
    · simpa only [d', δ', ite_eq_right hX1] using hdisc X (by omega) hXs
  have h := card_globalDomain_approx_product_full_of_discrepancy R (completeFaces s)
    (fun X => d' X.card) (fun X => δ' X.card) (completeFaces_positive s)
    (completeFaces_downClosed s)
    (fun X hX => hd' X.card (Finset.mem_Icc.mpr ((mem_completeFaces s X).mp hX)))
    (fun X hX => hδ' X.card (Finset.mem_Icc.mpr ((mem_completeFaces s X).mp hX)))
    (fun X hX => hdisc' X ((mem_completeFaces s X).mp hX).1
      ((mem_completeFaces s X).mp hX).2)
  rw [prod_completeFaces_by_card_from_two s d' (by simp [d']),
    sum_completeFaces_by_card_from_two s δ' (by simp [δ'])] at h
  have hp : (∏ j ∈ Finset.Icc 2 s, d' j ^ (Fintype.card I).choose j) =
      ∏ j ∈ Finset.Icc 2 s, d j ^ (Fintype.card I).choose j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj1 : j ≠ 1 := by have hj2 := (Finset.mem_Icc.mp hj).1; omega
    simp [d', hj1]
  have he : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ' j) =
      ∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj1 : j ≠ 1 := by have hj2 := (Finset.mem_Icc.mp hj).1; omega
    simp [δ', hj1]
  rw [hp, he] at h
  exact h

/-- Complete-complex counting from actual lower-subgraph clique-union
regularity. Singleton relations are full and exact; all density factors
and errors therefore start at rank two. -/
theorem card_completeDomain_approx_product_of_clique_regularity
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (hcoherent : ∀ X, R X ⊆ lowerDomain R X) (s : ℕ)
    (q : Finset I → ℕ) (d δ : ℕ → ℝ)
    (hsingle : ∀ X : Finset I, X.card = 1 → R X = Finset.univ)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hd : ∀ j ∈ Finset.Icc 2 s, d j ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j)
    (hreg : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s →
      RegularOn (R X) (lowerDomain R X)
        (LocalVertices.IsCliqueUnion
          (fun Z : Face (X.card - 1) I => R Z.val) X (q X)) (d X.card) (δ X.card)) :
    |((globalDomain R (completeFaces s)).card : ℝ) -
        (∏ j ∈ Finset.Icc 2 s, d j ^ (Fintype.card I).choose j) *
          (Fintype.card (∀ i, V i) : ℝ)| ≤
      (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) *
        (Fintype.card (∀ i, V i) : ℝ) := by
  apply card_completeDomain_approx_product_from_two_of_discrepancy R s d δ hsingle hd hδ
  intro X htwo hXs
  have ht := (regularOn_lowerDomain_iff_cliqueUnion (q := q X) R hcoherent
    htwo (⟨X, rfl⟩ : Face X.card I) (R X) (d X.card) (δ X.card)).mpr (hreg X htwo hXs)
  exact (FacePartition.regularOn_faceTest_one
    (e := (⟨X, rfl⟩ : Face X.card I)) (q := q X) ht (hq X htwo hXs)).discrepancyOn
    (hd X.card (Finset.mem_Icc.mpr ⟨htwo, hXs⟩))
    (hδ X.card (Finset.mem_Icc.mpr ⟨htwo, hXs⟩))

/-- Balanced relative counts for a complete regular complex, with the
error budget explicitly compared to its full layer-density product. -/
theorem card_completeDomain_relative_bounds_of_clique_regularity
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (hcoherent : ∀ X, R X ⊆ lowerDomain R X) (s : ℕ)
    (q : Finset I → ℕ) (d δ : ℕ → ℝ) (ε : ℝ)
    (hsingle : ∀ X : Finset I, X.card = 1 → R X = Finset.univ)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hd : ∀ j ∈ Finset.Icc 2 s, d j ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j)
    (hreg : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s →
      RegularOn (R X) (lowerDomain R X)
        (LocalVertices.IsCliqueUnion
          (fun Z : Face (X.card - 1) I => R Z.val) X (q X)) (d X.card) (δ X.card))
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      ε * ∏ j ∈ Finset.Icc 2 s, d j ^ (Fintype.card I).choose j) :
    (1 - ε) * (∏ j ∈ Finset.Icc 2 s, d j ^ (Fintype.card I).choose j) *
        (Fintype.card (∀ i, V i) : ℝ) ≤ (globalDomain R (completeFaces s)).card ∧
      ((globalDomain R (completeFaces s)).card : ℝ) ≤
        (1 + ε) * (∏ j ∈ Finset.Icc 2 s, d j ^ (Fintype.card I).choose j) *
          (Fintype.card (∀ i, V i) : ℝ) :=
  relative_bounds_of_abs_budget (Nat.cast_nonneg _)
    (card_completeDomain_approx_product_of_clique_regularity R hcoherent s q d δ
      hsingle hq hd hδ hreg) hbudget

end SingletonTransfer.Regularity.PartiteComplex
