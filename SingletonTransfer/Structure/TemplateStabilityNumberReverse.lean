module

public import SingletonTransfer.Structure.TemplateStabilityClassification

/-! # The reverse inequality for the least number of fixed templates -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

attribute [local instance] Classical.propDecidable

universe u v
variable {k t : ℕ} {ι : Type u} {C : ι → Type v}

theorem fixedTemplateStabilityNumber_le_of_stableRelativeTo
    {F : ∀ i, KGraph k (C i)} {T : Fin t → FiniteWeightedTemplate k}
    (hT : StableRelativeTo F T) : fixedTemplateStabilityNumber F ≤ (t : ℕ∞) := by
  have hex : ∃ s, ∃ T : Fin s → FiniteWeightedTemplate k, StableRelativeTo F T := ⟨t, T, hT⟩
  unfold fixedTemplateStabilityNumber
  rw [dite_eq_left hex]
  exact_mod_cast Nat.find_min' hex ⟨T, hT⟩

variable [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The least number of fixed templates for the family is at most that for
the exact single forbidden graph. This includes an infinite target number
and starts from an arbitrary target list, without a prescribed join form. -/
theorem fixedTemplateStabilityNumber_le_forbiddenGraph
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q) :
    fixedTemplateStabilityNumber F ≤
      fixedTemplateStabilityNumber (fun _ : Unit => forbiddenGraph F hF hk q hq) := by
  let H := forbiddenGraph F hF hk q hq
  by_cases hex : ∃ t, ∃ P : Fin t → FiniteWeightedTemplate k,
      StableRelativeTo (fun _ : Unit => H) P
  · obtain ⟨P, hP⟩ := Nat.find_spec hex
    obtain ⟨s, hs, T, _, _, _, hT⟩ := hP.exists_data_stability_list_le
      F hF hk q hq (optimalJoinMasses F hF hk q hq)
    calc
      fixedTemplateStabilityNumber F ≤ (s : ℕ∞) :=
        fixedTemplateStabilityNumber_le_of_stableRelativeTo hT
      _ ≤ (Nat.find hex : ℕ∞) := by exact_mod_cast hs
      _ = fixedTemplateStabilityNumber (fun _ : Unit => H) := by
        simp only [fixedTemplateStabilityNumber, dite_eq_left hex]
  · rw [(fixedTemplateStabilityNumber_eq_top_iff (fun _ : Unit => H)).mpr hex]
    exact le_top

end SingletonTransfer.Structure
