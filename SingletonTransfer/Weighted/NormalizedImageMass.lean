module

public import SingletonTransfer.Weighted.NormalizedRestriction

/-!
# Original masses of normalized induced color sets
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u
variable {V : Type u}

attribute [local instance] Classical.propDecidable

theorem mass_image_normalizedRestriction (μ : V → ℝ) (C : Finset V)
    (hC : mass μ C ≠ 0) (S : Finset C) :
    mass μ (S.image Subtype.val) = mass μ C * mass (normalizedRestriction μ C) S := by
  classical
  rw [mass, Finset.sum_image (by intro x _ y _ h; exact Subtype.ext h)]
  change (∑ x ∈ S, μ x.val) = mass μ C * ∑ x ∈ S, normalizedRestriction μ C x
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [normalizedRestriction]
  field_simp

theorem filter_image_subtype (C : Finset V) (S : Finset C) (p : V → Prop) :
    (S.image Subtype.val).filter p = (S.filter fun x => p x.val).image Subtype.val := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hp⟩
    exact ⟨y, ⟨hy, hp⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hp⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hp⟩

theorem mass_filter_image_normalizedRestriction (μ : V → ℝ) (C : Finset V)
    (hC : mass μ C ≠ 0) (S : Finset C) (p : V → Prop) :
    mass μ ((S.image Subtype.val).filter p) =
      mass μ C * mass (normalizedRestriction μ C) (S.filter fun x => p x.val) := by
  rw [filter_image_subtype, mass_image_normalizedRestriction μ C hC]

end SingletonTransfer.WeightedKernel
