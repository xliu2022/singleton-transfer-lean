module

public import SingletonTransfer.Structure.TemplateStabilityMinimal

/-!
# Removing duplicate profiles from actual stable template lists

After discarding templates that are never approached, one representative
per homomorphism profile suffices. Equal profiles give vanishing actual
edit distance between the canonical realizations. The resulting list is
minimum even among arbitrary order-dependent comparisons.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Filter
open scoped Topology

attribute [local instance] Classical.propDecidable

universe u v
variable {k s t : ℕ} {ι : Type u} {C : ι → Type v}

/-- Covering the profiles of one stable list by another preserves stability,
regardless of repetitions or the lengths of the two lists. -/
theorem StableRelativeTo.of_profile_cover
    {F : ∀ i, KGraph k (C i)} {P : Fin t → FiniteWeightedTemplate k}
    {Q : Fin s → FiniteWeightedTemplate k} (hP : StableRelativeTo F P)
    (hk : 0 < k) (hcover : ∀ i, ∃ j, (P i).profile = (Q j).profile) :
    StableRelativeTo F Q := by
  choose select hselect using hcover
  have hs : 0 < s := by
    have h := (select ⟨0, hP.1⟩).isLt
    omega
  have hrep : StableRelativeTo F (fun i => Q (select i)) := hP.of_profile_eq hk hselect
  refine ⟨hs, fun N G hG => ?_⟩
  apply squeeze_zero (fun _ => comparisonDistance_nonneg _ _) ?_ (hrep.2 N G hG)
  intro j
  obtain ⟨i, hi⟩ := exists_comparisonDistance_eq
    (fun i => (Q (select i)).realization (N j)) (G j) hP.1
  exact (comparisonDistance_le (fun a => (Q a).realization (N j)) (G j) (select i)).trans_eq
    hi.symm

/-- A stable list all of whose entries are actually approached can be
replaced by a shorter list with pairwise distinct profiles. -/
theorem StableRelativeTo.exists_distinct_profile_list
    {F : ∀ i, KGraph k (C i)} {P : Fin t → FiniteWeightedTemplate k}
    (hP : StableRelativeTo F P) (hk : 0 < k)
    (happroach : ∀ i, ApproachedTemplate F (P i)) :
    ∃ s ≤ t, ∃ Q : Fin s → FiniteWeightedTemplate k,
      StableRelativeTo F Q ∧ Function.Injective (fun a => (Q a).profile) ∧
      ∀ a, ApproachedTemplate F (Q a) := by
  let profiles : Finset (HomProfile k) := Finset.univ.image (fun i => (P i).profile)
  have hex (p : profiles) : ∃ i : Fin t, (P i).profile = p.val := by
    exact (Finset.mem_image.mp p.property).imp (fun _ h => h.2)
  choose representative hrep using hex
  let e := Finset.equivFinOfCardEq (s := profiles) rfl
  let Q : Fin profiles.card → FiniteWeightedTemplate k := fun a => P (representative (e.symm a))
  have hprofile (a : Fin profiles.card) : (Q a).profile = (e.symm a).val := hrep _
  have hcover (i : Fin t) : ∃ a, (P i).profile = (Q a).profile := by
    let p : profiles := ⟨(P i).profile, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    refine ⟨e p, ?_⟩
    rw [hprofile, Equiv.symm_apply_apply]
  refine ⟨profiles.card, ?_, Q, hP.of_profile_cover hk hcover, ?_, fun a => happroach _⟩
  · exact (Finset.card_image_le).trans (by simp)
  · intro a b hab
    apply e.symm.injective
    apply Subtype.ext
    exact (hprofile a).symm.trans (hab.trans (hprofile b))

/-- Any finite stable template list has a minimum sublist after retaining
actually approached entries and removing repeated profiles. -/
theorem StableRelativeTo.exists_distinct_approached_list
    {F : ∀ i, KGraph k (C i)} {P : Fin t → FiniteWeightedTemplate k}
    (hP : StableRelativeTo F P) (hk : 0 < k) (hF : ∀ i, (F i).edges.Nonempty) :
    ∃ s ≤ t, ∃ Q : Fin s → FiniteWeightedTemplate k,
      StableRelativeTo F Q ∧ Function.Injective (fun a => (Q a).profile) ∧
      ∀ a, ApproachedTemplate F (Q a) := by
  obtain ⟨s, hs, Q, hQ, hinj, ha⟩ := (hP.retained hF).exists_distinct_profile_list hk
    (retainedTemplate_approached F P)
  exact ⟨s, hs.trans (card_approachedIndices_le F P), Q, hQ, hinj, ha⟩

variable [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Existence of a finite stable fixed template list makes the least fixed
and arbitrary comparison numbers equal. -/
theorem StableRelativeTo.stabilityNumber_eq_fixedTemplateStabilityNumber
    {F : ∀ i, KGraph k (C i)} {P : Fin t → FiniteWeightedTemplate k}
    (hP : StableRelativeTo F P) (hk : 0 < k) (hF : ∀ i, (F i).edges.Nonempty) :
    stabilityNumber F = fixedTemplateStabilityNumber F := by
  obtain ⟨_, _, Q, hQ, hinj, ha⟩ := hP.exists_distinct_approached_list hk hF
  exact (stabilityNumber_eq_of_distinct_approached_template_list F Q hQ hinj ha).trans
    (fixedTemplateStabilityNumber_eq_of_distinct_approached_template_list F Q hQ hinj ha).symm

end SingletonTransfer.Structure
