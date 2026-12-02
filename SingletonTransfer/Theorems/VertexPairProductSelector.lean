module

public import SingletonTransfer.Theorems.WeightedShadowSelector
public import SingletonTransfer.Palette.ExplicitShadowSelectorParameters

/-!
# Vertex-pair product selection at the explicit manuscript bound

This endpoint has no analytic, sampling, kernel, or numerical side
premises. The actual positive weights need not maximize any objective.
Rainbow factors suffice for the finite obstruction construction.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w z y
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {W : Type w} [Fintype W] [DecidableEq W]
  {α : Type z} [Nonempty α] {C : α → Type y} [∀ a, Fintype (C a)]
  {P : ∀ i, Palette 3 (X i)} {T : Palette 3 W} {A : ∀ a, Palette 3 (C a)}

theorem exists_valid_factor_of_dense_shadow_product_hom {q h : ℕ}
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q)
    (hP : ∀ i, (P i).Rainbow) (hA : ∀ a, (A a).Rainbow)
    (hsize : ∀ a, Fintype.card (C a) ≤ h)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, IsProbabilityWeight (μ i))
    (hpos : ∀ i x, 0 < μ i x)
    (hdeg : ∀ i, (P i).AverageCoordinateDegreeAbove (μ i) (shadowSelectorThreshold q))
    (φ : Hom (pi P) T) (hT : RootClass A q T) :
    ∃ j, ∃ ρ : X j → Option (Fin q), ValidRootLabelling A (P j) ρ :=
  exists_valid_factor_of_product_hom_of_shadow_parameters
    (explicitShadowSelectorParameters hh hq) hP hA hsize hμ hpos hdeg φ hT

theorem exists_rootClass_image_factor_of_dense_shadow_product_hom {q h : ℕ}
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q)
    (hP : ∀ i, (P i).Rainbow) (hA : ∀ a, (A a).Rainbow)
    (hsize : ∀ a, Fintype.card (C a) ≤ h)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, IsProbabilityWeight (μ i))
    (hpos : ∀ i x, 0 < μ i x)
    (hdeg : ∀ i, (P i).AverageCoordinateDegreeAbove (μ i) (shadowSelectorThreshold q))
    (φ : Hom (pi P) T) (hT : RootClass A q T) :
    ∃ j, ∃ S : FinitePalette 3, RootClass A q S.palette ∧ Nonempty (Hom (P j) S.palette) := by
  obtain ⟨j, ρ, hρ⟩ := exists_valid_factor_of_dense_shadow_product_hom hh hq hP hA hsize
    hμ hpos hdeg φ hT
  exact ⟨j, (exists_rootClass_hom_iff_rootLabelling A (P j)).mpr ⟨ρ, hρ⟩⟩

end SingletonTransfer.Palette
