module

public import SingletonTransfer.Palette.HigherFaceCodegreeFormula

/-! # Bounds on the genuine independent-profile probabilities -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

open WeightedKernel

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v} [∀ J, Fintype (C J)]

theorem edgeProbability_mem (P : FacePalette k A C) (μ : ∀ J, C J → ℝ)
    (hμ : ∀ J, Palette.IsProbabilityWeight (μ J)) (E : Face k A) :
    P.edgeProbability μ E ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := isProbabilityWeight_pi (fun J : LocalFace E => hμ J.val)
  exact ⟨mass_nonneg hp.1 _, mass_le_one hp _⟩

theorem setProbability_mem (P : FacePalette k A C) (μ : ∀ J, C J → ℝ)
    (hμ : ∀ J, Palette.IsProbabilityWeight (μ J)) (E : Finset A) :
    P.setProbability μ E ∈ Set.Icc (0 : ℝ) 1 := by
  unfold setProbability
  split
  · exact P.edgeProbability_mem μ hμ _
  · exact ⟨le_rfl, by norm_num⟩

omit [∀ J, Fintype (C J)] in
theorem setProbability_face (P : FacePalette k A C) (μ : ∀ J, C J → ℝ) (E : Face k A) :
    P.setProbability μ E.val = P.edgeProbability μ E := by
  rw [setProbability, dite_eq_left E.property]

end SingletonTransfer.FacePalette
