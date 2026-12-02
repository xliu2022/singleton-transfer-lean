module

public import SingletonTransfer.Palette.ShadowSelectorFibers
public import SingletonTransfer.Palette.RootPatternCatalogue

/-!
# Actual root labels chosen from high sections

Priority only chooses among existing high sections. Adjacency excludes
repeated labels; an unlabelled color has every root-section mass below
the prescribed threshold.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open Palette

universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {W : Type w} {P : ∀ i, Palette 3 (X i)} {T : Palette 3 W} {q : ℕ}

attribute [local instance] Classical.propDecidable

def rootSectionLabels (μ : ∀ i, X i → ℝ) (φ : Hom (pi P) T)
    (R : Finset W) (e : R ↪ Fin q) (j : ι) (r : ℝ) (a : X j) : Option (Fin q) :=
  if h : ∃ z : R, r < productRootSectionMass μ φ z.val j a then some (e h.choose) else none

theorem rootSectionLabels_eq_none_iff (μ : ∀ i, X i → ℝ) (φ : Hom (pi P) T)
    (R : Finset W) (e : R ↪ Fin q) (j : ι) (r : ℝ) (a : X j) :
    rootSectionLabels μ φ R e j r a = none ↔
      ∀ z : R, productRootSectionMass μ φ z.val j a ≤ r := by
  by_cases h : ∃ z : R, r < productRootSectionMass μ φ z.val j a
  · rw [rootSectionLabels, dite_eq_left h]
    simp only [Option.some_ne_none, false_iff, not_forall, not_le]
    exact h
  · rw [rootSectionLabels, dite_eq_right h]
    simp only [true_iff]
    intro z
    exact le_of_not_gt (fun hz => h ⟨z, hz⟩)

theorem noRepeated_rootSectionLabels {μ : ∀ i, X i → ℝ}
    {K : ∀ i, X i → X i → ℝ} {r : ℝ}
    (hμ : ∀ i, IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i)) (hKpos : ∀ i x y, 0 ≤ K i x y)
    (hmean : ∀ i, MeanZeroBound (μ i) (K i) r)
    (hsupport : ∀ i, Supported (P i).Compatible (K i))
    (φ : Hom (pi P) T) (R : Finset W) (hR : NoRepeatedRoots T R)
    (e : R ↪ Fin q) (hr : 0 ≤ r) (j : ι) :
    NoRepeatedRootLabels (P j) (rootSectionLabels μ φ R e j r) := by
  intro t ht s u z hs hu
  by_contra hsu
  have hex (x : X j) (hx : rootSectionLabels μ φ R e j r x = some z) :
      ∃ a : R, e a = z ∧ r < productRootSectionMass μ φ a.val j x := by
    by_cases h : ∃ a : R, r < productRootSectionMass μ φ a.val j x
    · rw [rootSectionLabels, dite_eq_left h] at hx
      exact ⟨h.choose, Option.some.inj hx, h.choose_spec⟩
    · rw [rootSectionLabels, dite_eq_right h] at hx
      cases hx
  obtain ⟨a, ha, hsa⟩ := hex (t s) hs
  obtain ⟨b, hb, hub⟩ := hex (t u) hu
  have hab : b = a := e.injective (hb.trans ha.symm)
  subst b
  exact rootSectionSet_independent hμ hK hKpos hmean hsupport φ hR a.property hr j
    (t s) ((mem_rootSectionSet μ φ a.val j r _).mpr hsa)
    (t u) ((mem_rootSectionSet μ φ a.val j r _).mpr hub) ⟨t, ht, s, u, hsu, rfl, rfl⟩

end SingletonTransfer.WeightedKernel
