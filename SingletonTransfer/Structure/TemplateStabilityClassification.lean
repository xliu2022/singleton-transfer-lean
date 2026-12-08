module

public import SingletonTransfer.Structure.TemplateClassification
public import SingletonTransfer.Structure.TemplateRetention
public import SingletonTransfer.Structure.TemplateStabilityReverse
public import SingletonTransfer.Structure.TemplateProfileEdit

/-!
# Replacing an arbitrary target stability list by joined data templates

Only templates actually approached by near-extremal target graphs are
retained. Each retained template is classified by its genuine finite atomic
kernel. Profile equality then yields actual vanishing edit distance, so the
replacement list remains stable. The reverse finite join estimate returns
a stable list for the original forbidden family.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Filter
open scoped Topology BigOperators

attribute [local instance] Classical.propDecidable

universe u v
variable {k t : ℕ} {ι : Type u} {C : ι → Type v}

/-- Replacing each fixed template by a homomorphically equivalent finite
template preserves genuine edit stability. -/
theorem StableRelativeTo.of_profile_eq
    {F : ∀ i, KGraph k (C i)} {P Q : Fin t → FiniteWeightedTemplate k}
    (hP : StableRelativeTo F P) (hk : 0 < k) (hprofile : ∀ i, (P i).profile = (Q i).profile) :
    StableRelativeTo F Q := by
  refine ⟨hP.1, ?_⟩
  intro N G hG
  have herr : Tendsto (fun j => ∑ i,
      editDistance ((P i).realization (N j)) ((Q i).realization (N j))) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ =>
      (P i).tendsto_editDistance_realization_of_profile_eq_of_tendsto
        (Q i) hk (hprofile i) N hG.1)
  apply squeeze_zero (fun _ => comparisonDistance_nonneg _ _)
    (fun j => comparisonDistance_change_comparisons_le
      (fun i => (P i).realization (N j)) (fun i => (Q i).realization (N j)) (G j) hP.1)
  simpa only [zero_add] using (hP.2 N G hG).add herr

theorem stableRelativeTo_iff_of_profile_eq
    (F : ∀ i, KGraph k (C i)) (P Q : Fin t → FiniteWeightedTemplate k)
    (hk : 0 < k) (hprofile : ∀ i, (P i).profile = (Q i).profile) :
    StableRelativeTo F P ↔ StableRelativeTo F Q :=
  ⟨fun h => h.of_profile_eq hk hprofile,
    fun h => h.of_profile_eq hk (fun i => (hprofile i).symm)⟩

variable [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Every retained target template is replaced by an actual joined data
template. The data templates are genuinely free and extremal, and both the
joined list and the data list satisfy the actual stability definition. -/
theorem StableRelativeTo.exists_join_dataTemplates
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density F))
    {P : Fin t → FiniteWeightedTemplate k}
    (hP : StableRelativeTo (fun _ : Unit => forbiddenGraph F hF hk q hq) P) :
    ∃ T : Fin (approachedIndices (fun _ : Unit => forbiddenGraph F hF hk q hq) P).card →
        FiniteWeightedTemplate k,
      (∀ a i, (T a).kernel.homDensity (T a).measure (F i) = 0) ∧
      (∀ a, (T a).kernel.edgeDensity (T a).measure = OrdinaryDensity.density F) ∧
      (∀ a, (retainedTemplates (fun _ : Unit => forbiddenGraph F hF hk q hq) P a).profile =
        ((T a).join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one).profile) ∧
      StableRelativeTo (fun _ : Unit => forbiddenGraph F hF hk q hq)
        (fun a => (T a).join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one) ∧
      StableRelativeTo F T := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+3 := ⟨k-3, (Nat.sub_add_cancel hk).symm⟩
  let H := forbiddenGraph F hF hk q hq
  have hHedge : H.edges.Nonempty := (proposition_2_3.{u, v, 0} F hF hk q hq).2.2.2.2.1
  have hret : StableRelativeTo (fun _ : Unit => H) (retainedTemplates (fun _ : Unit => H) P) :=
    hP.retained (fun _ => hHedge)
  choose T hfree hext hprofile using fun a =>
    (retainedTemplate_approached (fun _ : Unit => H) P a).exists_join_dataTemplate F hF hq M
  have hjoin : StableRelativeTo (fun _ : Unit => H)
      (fun a => (T a).join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one) :=
    hret.of_profile_eq (by omega) hprofile
  exact ⟨T, hfree, hext, hprofile, hjoin,
    stableRelativeTo_data_of_join F hF hk q hq M T hjoin⟩

/-- An arbitrary stable target list yields a stable data list with no more
entries. Both lists in the conclusion consist of genuine finite templates. -/
theorem StableRelativeTo.exists_data_stability_list_le
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density F))
    {P : Fin t → FiniteWeightedTemplate k}
    (hP : StableRelativeTo (fun _ : Unit => forbiddenGraph F hF hk q hq) P) :
    ∃ s ≤ t, ∃ T : Fin s → FiniteWeightedTemplate k,
      (∀ a i, (T a).kernel.homDensity (T a).measure (F i) = 0) ∧
      (∀ a, (T a).kernel.edgeDensity (T a).measure = OrdinaryDensity.density F) ∧
      StableRelativeTo (fun _ : Unit => forbiddenGraph F hF hk q hq)
        (fun a => (T a).join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one) ∧
      StableRelativeTo F T := by
  obtain ⟨T, hfree, hext, _, hjoin, hdata⟩ := hP.exists_join_dataTemplates F hF hk q hq M
  exact ⟨_, card_approachedIndices_le _ P, T, hfree, hext, hjoin, hdata⟩

end SingletonTransfer.Structure
