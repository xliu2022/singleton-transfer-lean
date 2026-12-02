module

public import SingletonTransfer.Palette.ShadowFaceFamily
public import SingletonTransfer.Palette.HomDensityRestriction

/-!
# Actual shadow coordinates in weighted palette counts

An unused source colour integrates to one. Consequently conditioning the
host palette costs one retained-mass factor per used source colour, with
no contribution from isolated source colours.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} {V : Type v} [Fintype I] [Fintype V]
  [DecidableEq I]

theorem homDensity_finiteSupport (A : Palette k I) (P : Palette k V)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) :
    homDensity A.finiteSupportPalette P μ = homDensity A P μ := by
  classical
  have hiff (f : I → V) : f ∈ homFunctions A P ↔
      f ∘ Subtype.val ∈ homFunctions A.finiteSupportPalette P := by
    constructor
    · intro hf
      apply mem_homFunctions.mpr
      intro t ht
      exact mem_homFunctions.mp hf _ ((A.mem_finiteSupportPalette _).mp ht)
    · intro hf
      apply mem_homFunctions.mpr
      intro t ht
      let t' : Fin k → A.finiteTupleSupport :=
        fun j => ⟨t j, A.finite_tuple_mem_support ht j⟩
      exact mem_homFunctions.mp hf t' ((A.mem_finiteSupportPalette _).mpr ht)
  rw [homDensity_eq_mean, homDensity_eq_mean]
  calc
    _ = mean (piWeight (fun _ : I => μ))
        (fun f => indicator (homFunctions A.finiteSupportPalette P) (f ∘ Subtype.val)) :=
      by
        have h := (mean_restrict_injective (fun _ : I => μ) (fun _ => hμ)
          (Subtype.val : A.finiteTupleSupport → I) Subtype.val_injective
          (indicator (homFunctions A.finiteSupportPalette P))).symm
        exact (mean_instances _ _ _ _).trans h
    _ = _ := by
      congr 1
      · exact Subsingleton.elim _ _
      · funext f
        simp only [indicator, hiff f]
        split_ifs <;> rfl

theorem support_mass_pow_mul_homDensity_induce_le
    (A : Palette k I) (P : Palette k V) {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) (S : Finset V) (hS : 0 < mass μ S) :
    (mass μ S) ^ A.finiteTupleSupport.card *
      homDensity A (P.induce S) (normalizedRestriction μ S) ≤ homDensity A P μ := by
  have h := mass_pow_mul_homDensity_induce_le A.finiteSupportPalette P hμ.1 S hS
  rw [Fintype.card_coe,
    homDensity_finiteSupport A (P.induce S) (isProbabilityWeight_normalizedRestriction hμ.1 S hS),
    homDensity_finiteSupport A P hμ] at h
  exact h

end SingletonTransfer.Palette
