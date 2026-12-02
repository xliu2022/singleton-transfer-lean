module

public import SingletonTransfer.Regularity.LabelEditBounds

/-!
# Exact source edits after extension along an injection

A source on a smaller actual domain is extended to a fixed ambient domain.
The ambient source is retained outside the injected image. Every edited
point therefore has one and only one preimage, so its edit count is exact.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {Y : Type v} {C : Type w}
  [Fintype X] [Fintype Y] [DecidableEq Y]

/-- Extending an actual source preserves precisely its injected edit set. -/
theorem changedLabels_extend_eq_image (ι : X → Y) (hι : Function.Injective ι)
    (H : Y → C) (f : X → C) :
    changedLabels H (Function.extend ι f H) =
      (changedLabels (H ∘ ι) f).image ι := by
  ext y
  constructor
  · intro hy
    have hne := (mem_changedLabels _ _ y).mp hy
    by_cases hpre : ∃ x, ι x = y
    · obtain ⟨x, rfl⟩ := hpre
      refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
      apply (mem_changedLabels _ _ x).mpr
      simpa only [Function.comp_apply, hι.extend_apply] using hne
    · exact False.elim (hne (Function.extend_apply' f H y hpre).symm)
  · rintro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    apply (mem_changedLabels _ _ _).mpr
    simpa only [Function.comp_apply, hι.extend_apply] using
      (mem_changedLabels _ _ x).mp hx

/-- The ambient edit count has no multiplicity or complement contribution. -/
theorem card_changedLabels_extend (ι : X → Y) (hι : Function.Injective ι)
    (H : Y → C) (f : X → C) :
    (changedLabels H (Function.extend ι f H)).card =
      (changedLabels (H ∘ ι) f).card := by
  rw [changedLabels_extend_eq_image ι hι H f]
  exact Finset.card_image_of_injective _ hι

/-- Two sources extended using one ambient default have exactly the same
edit set as their local sources, transported by the actual injection. -/
theorem changedLabels_two_extensions_eq_image (ι : X → Y)
    (hι : Function.Injective ι) (H : Y → C) (f g : X → C) :
    changedLabels (Function.extend ι f H) (Function.extend ι g H) =
      (changedLabels f g).image ι := by
  ext y
  constructor
  · intro hy
    have hne := (mem_changedLabels _ _ y).mp hy
    by_cases hpre : ∃ x, ι x = y
    · obtain ⟨x, rfl⟩ := hpre
      refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
      apply (mem_changedLabels _ _ x).mpr
      simpa only [hι.extend_apply] using hne
    · exact False.elim (hne (by
        rw [Function.extend_apply' f H y hpre, Function.extend_apply' g H y hpre]))
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    apply (mem_changedLabels _ _ _).mpr
    simpa only [hι.extend_apply] using (mem_changedLabels _ _ x).mp hx

/-- Changing the source on a fixed injected domain preserves its edit count. -/
theorem card_changedLabels_two_extensions (ι : X → Y)
    (hι : Function.Injective ι) (H : Y → C) (f g : X → C) :
    (changedLabels (Function.extend ι f H) (Function.extend ι g H)).card =
      (changedLabels f g).card := by
  rw [changedLabels_two_extensions_eq_image ι hι H f g]
  exact Finset.card_image_of_injective _ hι

end SingletonTransfer.Regularity
