module

public import SingletonTransfer.Regularity.CompleteComplexCounts
public import SingletonTransfer.Regularity.ComplexNonempty

/-!
# Complete counting with regularity only on realized boundaries

Full singleton relations have exact zero discrepancy. On higher faces,
clique-union regularity is required only when the actual lower domain is
nonempty. The strict product budget proves those nonemptiness statements
before the complete counting theorem is used.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- Conditional clique regularity on higher faces supplies all their
actual one-test discrepancies, with no unrealized boundary assumptions. -/
theorem complete_discrepancy_of_conditional_clique_regularity
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (hcoherent : ∀ X, R X ⊆ lowerDomain R X) (s : ℕ)
    (q : Finset I → ℕ) (d δ : ℕ → ℝ)
    (hsingle : ∀ X : Finset I, X.card = 1 → R X = Finset.univ)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hd : ∀ j ∈ Finset.Icc 2 s, d j ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j)
    (hreg : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s →
      (lowerDomain R X).Nonempty →
      RegularOn (R X) (lowerDomain R X)
        (LocalVertices.IsCliqueUnion
          (fun Z : Face (X.card - 1) I => R Z.val) X (q X)) (d X.card) (δ X.card))
    (hgap : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) <
      ∏ j ∈ Finset.Icc 2 s, d j ^ (Fintype.card I).choose j) :
    ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s →
      DiscrepancyOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X.card) (δ X.card) := by
  let d' (j : ℕ) : ℝ := if j = 1 then 1 else d j
  let δ' (j : ℕ) : ℝ := if j = 1 then 0 else δ j
  have hd' : ∀ X ∈ completeFaces (I := I) s, d' X.card ∈ Set.Icc (0 : ℝ) 1 := by
    intro X hX
    have hx := (mem_completeFaces s X).mp hX
    by_cases hX1 : X.card = 1
    · simp [d', hX1]
    · simpa only [d', ite_eq_right hX1] using hd X.card (Finset.mem_Icc.mpr ⟨by omega, hx.2⟩)
  have hδ' : ∀ X ∈ completeFaces (I := I) s, 0 ≤ δ' X.card := by
    intro X hX
    have hx := (mem_completeFaces s X).mp hX
    by_cases hX1 : X.card = 1
    · simp [δ', hX1]
    · simpa only [δ', ite_eq_right hX1] using hδ X.card (Finset.mem_Icc.mpr ⟨by omega, hx.2⟩)
  have hlocal : ∀ X ∈ completeFaces (I := I) s, (lowerDomain R X).Nonempty →
      DiscrepancyOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d' X.card) (δ' X.card) := by
    intro X hX hΩ
    have hx := (mem_completeFaces s X).mp hX
    by_cases hX1 : X.card = 1
    · rw [hsingle X hX1, lowerDomain_eq_univ_of_card_le_one R (by omega)]
      simp only [d', δ', hX1, ite_eq_left rfl]
      intro B _ _
      simp [discrepancy]
    · have ht := (regularOn_lowerDomain_iff_cliqueUnion (q := q X) R hcoherent
        (by omega : 2 ≤ X.card) (⟨X, rfl⟩ : Face X.card I)
        (R X) (d X.card) (δ X.card)).mpr (hreg X (by omega) hx.2 hΩ)
      have hD := (FacePartition.regularOn_faceTest_one
        (e := (⟨X, rfl⟩ : Face X.card I)) (q := q X) ht (hq X (by omega) hx.2)).discrepancyOn
        (hd X.card (Finset.mem_Icc.mpr ⟨by omega, hx.2⟩))
        (hδ X.card (Finset.mem_Icc.mpr ⟨by omega, hx.2⟩))
      simpa only [d', δ', ite_eq_right hX1] using hD
  have hprod : (∏ X ∈ completeFaces (I := I) s, d' X.card) =
      ∏ j ∈ Finset.Icc 2 s, d j ^ (Fintype.card I).choose j := by
    rw [prod_completeFaces_by_card_from_two s d' (by simp [d'])]
    apply Finset.prod_congr rfl
    intro j hj
    have hj1 : j ≠ 1 := by have ht := (Finset.mem_Icc.mp hj).1; omega
    simp [d', hj1]
  have hsum : (∑ X ∈ completeFaces (I := I) s, δ' X.card) =
      ∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j := by
    rw [sum_completeFaces_by_card_from_two s δ' (by simp [δ'])]
    apply Finset.sum_congr rfl
    intro j hj
    have hj1 : j ≠ 1 := by have ht := (Finset.mem_Icc.mp hj).1; omega
    simp [δ', hj1]
  have hD := discrepancyOn_of_nonempty_lowerDomains R (completeFaces s)
    (fun X => d' X.card) (fun X => δ' X.card)
    (completeFaces_positive s) (completeFaces_downClosed s) hd' hδ' hlocal
    (by rwa [hprod, hsum])
  intro X hX hXs
  have hX1 : X.card ≠ 1 := by omega
  simpa only [d', δ', ite_eq_right hX1] using
    hD X ((mem_completeFaces s X).mpr ⟨by omega, hXs⟩)

/-- Complete counting now requires regularity only on the boundaries that
are actually realized; the strict budget proves the missing realizations. -/
theorem card_completeDomain_approx_product_of_conditional_clique_regularity
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (hcoherent : ∀ X, R X ⊆ lowerDomain R X) (s : ℕ)
    (q : Finset I → ℕ) (d δ : ℕ → ℝ)
    (hsingle : ∀ X : Finset I, X.card = 1 → R X = Finset.univ)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hd : ∀ j ∈ Finset.Icc 2 s, d j ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j)
    (hreg : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s →
      (lowerDomain R X).Nonempty →
      RegularOn (R X) (lowerDomain R X)
        (LocalVertices.IsCliqueUnion
          (fun Z : Face (X.card - 1) I => R Z.val) X (q X)) (d X.card) (δ X.card))
    (hgap : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) <
      ∏ j ∈ Finset.Icc 2 s, d j ^ (Fintype.card I).choose j) :
    |((globalDomain R (completeFaces s)).card : ℝ) -
        (∏ j ∈ Finset.Icc 2 s, d j ^ (Fintype.card I).choose j) *
          (Fintype.card (∀ i, V i) : ℝ)| ≤
      (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) *
        (Fintype.card (∀ i, V i) : ℝ) :=
  card_completeDomain_approx_product_from_two_of_discrepancy R s d δ hsingle hd hδ
    (complete_discrepancy_of_conditional_clique_regularity
      R hcoherent s q d δ hsingle hq hd hδ hreg hgap)

end SingletonTransfer.Regularity.PartiteComplex
