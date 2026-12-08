module

public import SingletonTransfer.Structure.TemplateFreeRealization
public import SingletonTransfer.Structure.TemplateStabilitySeparation

/-!
# Minimality of finite stable template lists with distinct profiles

Actual approach is enough: it forces the canonical template graphs to be
free at every order and near-extremal along all integer orders. Distinct
profiles then force distinct comparison graphs in every stable list.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph

attribute [local instance] Classical.propDecidable

universe u v
variable {k s : ℕ} {ι : Type u} {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- A stable list of genuinely approached templates with distinct profiles
has minimum size even among arbitrary order-dependent comparison graphs. -/
theorem stabilityNumber_eq_of_distinct_approached_template_list
    (F : ∀ i, KGraph k (C i)) (T : Fin s → FiniteWeightedTemplate k)
    (hstable : StableRelativeTo F T)
    (hinj : Function.Injective (fun a => (T a).profile))
    (hT : ∀ a, ApproachedTemplate F (T a)) : stabilityNumber F = (s : ℕ∞) :=
  stabilityNumber_eq_of_distinct_template_list F T hstable hinj
    (fun a => (hT a).realizations_nearExtremal)

/-- The same list is minimum among fixed template lists. Both notions of
stability number therefore agree under these concrete hypotheses. -/
theorem fixedTemplateStabilityNumber_eq_of_distinct_approached_template_list
    (F : ∀ i, KGraph k (C i)) (T : Fin s → FiniteWeightedTemplate k)
    (hstable : StableRelativeTo F T)
    (hinj : Function.Injective (fun a => (T a).profile))
    (hT : ∀ a, ApproachedTemplate F (T a)) :
    fixedTemplateStabilityNumber F = (s : ℕ∞) := by
  apply le_antisymm (fixedTemplateStabilityNumber_le_of_stableRelativeTo hstable)
  rw [← stabilityNumber_eq_of_distinct_approached_template_list F T hstable hinj hT]
  exact stabilityNumber_le_fixedTemplateStabilityNumber F

end SingletonTransfer.Structure
