module

public import SingletonTransfer.Regularity.UnaryPartitionGeometry
public import SingletonTransfer.Weighted.DenseSamples

/-! Exact cell mass decompositions and the discarded coarse profile budget. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.UnaryPartition

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v
attribute [local instance] Classical.propDecidable

variable {X : Type u} [Fintype X] {J : Type v} [Fintype J] [DecidableEq J]

/-- The mass of an actual relation inside one product cell. -/
theorem mass_inter_profile_eq (P : UnaryPartition X) (E : Finset (J → X))
    (a : J → Fin P.size) :
    mass (uniformWeight (J → X)) (E ∩ labelCell (P.profile J) a) =
      (∏ i, P.labelMass (a i)) * relativeDensity E (labelCell (P.profile J) a) := by
  rw [show (∏ i, P.labelMass (a i)) =
    cellMass (uniformWeight (J → X)) (P.profile J) a from (P.cellMass_profile_eq_prod a).symm]
  rw [mass_uniform, cellMass_uniform]
  calc
    _ = (relativeDensity E (labelCell (P.profile J) a) *
        ((labelCell (P.profile J) a).card : ℝ)) / Fintype.card (J → X) := by
      rw [relativeDensity_mul_card]
    _ = _ := by ring

/-- Every actual relation is the disjoint sum of its actual profile sections. -/
theorem sum_mass_inter_profile (P : UnaryPartition X) (E : Finset (J → X)) :
    (∑ a, mass (uniformWeight (J → X)) (E ∩ labelCell (P.profile J) a)) =
      mass (uniformWeight (J → X)) E := by
  have heq a : E ∩ labelCell (P.profile J) a = E.filter fun x => P.profile J x = a := by
    ext x
    simp only [Finset.mem_inter, mem_labelCell, Finset.mem_filter]
  simp only [heq]
  exact sum_mass_fibers _ _ _

/-- Total product mass outside distinct active coarse profiles. -/
def discardedProfileMass (P : UnaryPartition X) (J : Type v) [Fintype J] [DecidableEq J]
    (κ : ℝ) : ℝ :=
  ∑ a ∈ (P.goodProfiles J κ)ᶜ, ∏ i, P.labelMass (a i)

theorem discardedProfileMass_nonneg (P : UnaryPartition X) (κ : ℝ) :
    0 ≤ P.discardedProfileMass J κ :=
  Finset.sum_nonneg fun a _ => Finset.prod_nonneg fun i _ => P.labelMass_nonneg (a i)

/-- The excluded-profile sum is its actual uniform tuple probability. -/
theorem discardedProfileMass_eq_mean (P : UnaryPartition X) (κ : ℝ) :
    P.discardedProfileMass J κ = mean (uniformWeight (J → X))
      (fun x => if P.profile J x ∈ P.goodProfiles J κ then 0 else 1) := by
  have h := mean_pushWeight (P.profile J) (uniformWeight (J → X))
    (indicator (P.goodProfiles J κ)ᶜ)
  rw [mean_indicator] at h
  calc
    _ = mass (Palette.pushWeight (P.profile J) (uniformWeight (J → X)))
        (P.goodProfiles J κ)ᶜ :=
      Finset.sum_congr rfl fun a _ => (P.cellMass_profile_eq_prod a).symm
    _ = _ := by
      rw [h]
      congr 1
      funext x
      by_cases hx : P.profile J x ∈ P.goodProfiles J κ <;>
        simp only [Function.comp_apply, indicator, Finset.mem_compl, hx,
          not_true_eq_false, not_false_eq_true, ite_true, ite_false]

variable [Nonempty X]

/-- Active product profiles have total mass at most one. -/
theorem sum_goodProfile_weight_le_one (P : UnaryPartition X) (κ : ℝ) :
    (∑ a ∈ P.goodProfiles J κ, ∏ i, P.labelMass (a i)) ≤ 1 := by
  exact mass_le_one (isProbabilityWeight_pi (fun _ : J => P.isProbabilityWeight_labelMass)) _

/-- Discarding small coarse cells and repeated coarse labels costs only
these two actual probabilities. -/
theorem discardedProfileMass_le (P : UnaryPartition X) {κ B : ℝ}
    (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hcap : ∀ a, P.labelMass a ≤ B) :
    P.discardedProfileMass J κ ≤ (Fintype.card J : ℝ)^2 * B +
      (Fintype.card J : ℝ) * P.size * κ := by
  rw [P.discardedProfileMass_eq_mean κ]
  have hpoint (x : J → X) :
      (if P.profile J x ∈ P.goodProfiles J κ then (0 : ℝ) else 1) ≤
      (if Function.Injective (P.profile J x) then 0 else 1) +
        (if ∃ i, P.labelMass (P.label (x i)) < κ then 1 else 0) := by
    by_cases hi : Function.Injective (P.profile J x)
    · by_cases hs : ∃ i, P.labelMass (P.label (x i)) < κ
      · split_ifs <;> norm_num
      · have hg : P.profile J x ∈ P.goodProfiles J κ :=
          (P.mem_goodProfiles κ _).mpr ⟨hi, fun i => le_of_not_gt (fun h => hs ⟨i,h⟩)⟩
        simp only [hg, hi, hs, ite_true, ite_false, add_zero, le_refl]
    · split_ifs <;> norm_num
  have hm := mean_mono (isProbabilityWeight_uniformWeight (V := J → X)).1 hpoint
  rw [mean_add] at hm
  exact hm.trans (add_le_add (P.mean_noninjective_profile_le hB hcap)
    (P.mean_small_profile_le hκ))

end SingletonTransfer.Regularity.UnaryPartition
