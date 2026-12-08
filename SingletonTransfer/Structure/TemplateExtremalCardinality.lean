module

public import SingletonTransfer.Structure.TemplateStabilityDeduplication
public import Mathlib.Data.Set.Card

/-!
# A finite stable template list determines the exact extremal profile count

The finite profile space is described without a general kernel inverse
representation theorem. Its number of points equals both the arbitrary
comparison stability number and the fixed template stability number.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph

attribute [local instance] Classical.propDecidable

universe u
variable {k t : ℕ} {ι : Type u} [Fintype ι]

/-- Whenever a finite fixed template list is stable, the ordinary stability
number equals the cardinality of the entire finite-limit extremal space. -/
theorem StableRelativeTo.stabilityNumber_eq_extremalProfiles_ncard
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    {P : Fin t → FiniteWeightedTemplate k}
    (hP : StableRelativeTo (fun i => (F i).2) P) :
    stabilityNumber (fun i => (F i).2) = ((extremalProfiles F).ncard : ℕ∞) := by
  obtain ⟨s, _, Q, hQ, hinj, ha⟩ := hP.exists_distinct_approached_list (by omega) hF
  have he : extremalProfiles F = Set.range (fun a => (Q a).profile) := by
    rw [hQ.extremalProfiles_eq_approached_profiles F hk hF]
    ext p
    constructor
    · rintro ⟨a, _, he⟩
      exact ⟨a, he⟩
    · rintro ⟨a, he⟩
      exact ⟨a, ha a, he⟩
  have hc : (extremalProfiles F).ncard = s := by
    rw [he, Set.ncard_range_of_injective hinj, Nat.card_fin]
  rw [hc]
  exact stabilityNumber_eq_of_distinct_approached_template_list _ Q hQ hinj ha

/-- The fixed template stability number has the same exact cardinality. -/
theorem StableRelativeTo.fixedTemplateStabilityNumber_eq_extremalProfiles_ncard
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    {P : Fin t → FiniteWeightedTemplate k}
    (hP : StableRelativeTo (fun i => (F i).2) P) :
    fixedTemplateStabilityNumber (fun i => (F i).2) = ((extremalProfiles F).ncard : ℕ∞) := by
  rw [← hP.stabilityNumber_eq_fixedTemplateStabilityNumber (by omega) hF]
  exact hP.stabilityNumber_eq_extremalProfiles_ncard F hk hF

end SingletonTransfer.Structure
