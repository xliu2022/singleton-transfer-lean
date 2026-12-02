module

public import SingletonTransfer.Regularity.UnaryRepresentativeSelection

/-!
# Actual selected fine labels for every coarse label

Every active coarse cell receives its sampled fine label. Unused coarse
labels receive the fine label of one active cell. Thus every selected fine
cell has positive controlled mass, including labels used only by isolated
vertices in a later linear lift.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.UnaryPartition

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w
attribute [local instance] Classical.propDecidable

variable {X : Type u} [Fintype X] [Nonempty X]

/-- Positive total vertex mass guarantees an active coarse cell. -/
theorem goodLabels_nonempty (P : UnaryPartition X) {κ : ℝ}
    (hκ : (P.size : ℝ) * κ < 1) : (P.goodLabels κ).Nonempty := by
  by_contra hn
  have hle : ∑ a, P.labelMass a ≤ ∑ _a : Fin P.size, κ := by
    apply Finset.sum_le_sum
    intro a _
    have ha : a ∉ P.goodLabels κ := fun ha => hn ⟨a, ha⟩
    exact (lt_of_not_ge (fun h => ha ((P.mem_goodLabels κ a).mpr h))).le
  rw [(P.isProbabilityWeight_labelMass).2] at hle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  exact (not_lt_of_ge hle) hκ

variable {J : Type v} [Fintype J] [DecidableEq J] {C : Type w} [Fintype C]

/-- Total weighted coarse-to-selected density change on distinct active
profiles. This depends only on the actual selected fine labels. -/
def selectedDensityError (P Q : UnaryPartition X) (κ : ℝ)
    (E : C → Finset (J → X)) (b : Fin P.size → Fin Q.size) : ℝ :=
  ∑ c, ∑ a ∈ P.goodProfiles J κ, (∏ i, P.labelMass (a i)) *
    |relativeDensity (E c) (labelCell (Q.profile J) (b ∘ a)) -
      relativeDensity (E c) (labelCell (P.profile J) a)|

omit [Nonempty X] in
theorem selectedDensityError_nonneg (P Q : UnaryPartition X) (κ : ℝ)
    (E : C → Finset (J → X)) (b : Fin P.size → Fin Q.size) :
    0 ≤ P.selectedDensityError Q κ E b :=
  Finset.sum_nonneg fun _c _ => Finset.sum_nonneg fun a _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => P.labelMass_nonneg (a i)) (abs_nonneg _)

/-- Simultaneous selection directly in terms of actual fine-cell labels. -/
theorem exists_selected_profiles (P Q : UnaryPartition X) (hQP : Q.Refines P)
    (E : C → Finset (J → X)) {κ α β δ η : ℝ}
    (hκ : 0 < κ) (hκsize : (P.size : ℝ) * κ < 1)
    (hα : 0 ≤ α) (hβ : 0 < β) (hη : 0 ≤ η)
    (hgap : Q.familyEnergy E - P.familyEnergy E ≤ η ^ 2)
    (hbad : ∀ c, Q.badMass (E c) δ ≤ δ)
    (hbudget : (Fintype.card C : ℝ) * η / β +
      (Fintype.card C : ℝ) * δ / κ ^ Fintype.card J + (Q.size : ℝ) * α / κ < 1) :
    ∃ b : Fin P.size → Fin Q.size,
      (∀ a, α ≤ Q.labelMass (b a)) ∧
      (∀ c a, a ∈ P.goodProfiles J κ →
        RegularOn (E c) (labelCell (Q.profile J) (b ∘ a))
          RectangleTest (relativeDensity (E c) (labelCell (Q.profile J) (b ∘ a))) δ) ∧
      P.selectedDensityError Q κ E b < β := by
  obtain ⟨σ, hσ, hlarge, hreg, herror⟩ :=
    P.exists_representatives Q hQP E hκ hα hβ hη hgap hbad hbudget
  obtain ⟨a₀, ha₀⟩ := P.goodLabels_nonempty hκsize
  let b : Fin P.size → Fin Q.size := fun a =>
    if a ∈ P.goodLabels κ then Q.label (σ a) else Q.label (σ a₀)
  have hb (a : Fin P.size) (ha : a ∈ P.goodLabels κ) : b a = Q.label (σ a) := by
    simp only [b, ha, ite_true]
  have hcoarse (a : J → Fin P.size) (ha : a ∈ P.goodProfiles J κ) :
      P.profile J (σ ∘ a) = a := by
    funext i
    exact hσ (a i) ((P.mem_goodLabels κ (a i)).mpr (((P.mem_goodProfiles κ a).mp ha).2 i))
  have hfine (a : J → Fin P.size) (ha : a ∈ P.goodProfiles J κ) :
      Q.profile J (σ ∘ a) = b ∘ a := by
    funext i
    exact (hb (a i) ((P.mem_goodLabels κ (a i)).mpr
      (((P.mem_goodProfiles κ a).mp ha).2 i))).symm
  refine ⟨b, ?_, ?_, ?_⟩
  · intro a
    by_cases ha : a ∈ P.goodLabels κ
    · rw [hb a ha]
      exact hlarge a ha
    · simpa only [b, ha, ite_false] using hlarge a₀ ha₀
  · intro c a ha
    simpa only [hfine a ha] using hreg c a ha
  · have heq : P.selectedDensityError Q κ E b =
        P.observedFamily κ (fun c => densityChange P Q (E c)) σ := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro a ha
      simp only [densityChange, hcoarse a ha, hfine a ha]
    rw [heq]
    exact herror

end SingletonTransfer.Regularity.UnaryPartition
