module

public import SingletonTransfer.Regularity.ParentHierarchyRegularity
public import SingletonTransfer.Regularity.SelectedHierarchyRelations

/-!
# Inputs for completing the crossing part of a child hierarchy

The family of parent-crossing faces is downward closed. Actual parent
regularity with the stated volume ratios gives `RegularCellsOn` on that
family. A completion preserving precisely those labels refines the whole
pulled-back hierarchy, since its other labels are constant defaults.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} {J : Type v} [Fintype J]

/-- All child faces whose vertices have pairwise distinct parent types. -/
def parentCrossingFamily (τ : J → I) : Finset (Finset J) :=
  Finset.univ.filter fun X => Set.InjOn τ (↑X : Set J)

@[simp] theorem mem_parentCrossingFamily (τ : J → I) (X : Finset J) :
    X ∈ parentCrossingFamily τ ↔ Set.InjOn τ (↑X : Set J) := by
  simp only [parentCrossingFamily, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every subface of a parent-crossing face is itself parent-crossing. -/
theorem parentCrossingFamily_downClosed (τ : J → I) :
    ∀ X ∈ parentCrossingFamily τ, ∀ Y, Y ⊆ X → Y ∈ parentCrossingFamily τ := by
  intro X hX Y hYX
  exact (mem_parentCrossingFamily τ Y).mpr ((mem_parentCrossingFamily τ X).mp hX |>.mono hYX)

variable [Fintype I] {V : I → Type w} {W : J → Type z}
  {s : ℕ} {a : ℕ → ℕ}

/-- A crossing-preserving completion refines the entire old pullback,
including the collision faces on which the old labels were constants. -/
theorem Labeling.AgreesOnFaces.refines_parentPullback
    (P : Labeling V s a) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (d : Profile J s a) {Q : Labeling W s a}
    (h : Q.AgreesOnFaces (P.parentPullback τ ι d) (parentCrossingFamily τ)) :
    Q.Refines (P.parentPullback τ ι d) :=
  Labeling.refines_parentPullback_of_crossing_agreement P τ ι d Q
    (fun X hX x => h X ((mem_parentCrossingFamily τ X.val).mpr hX) x)

variable [∀ i, Fintype (V i)] [∀ j, Fintype (W j)] [LinearOrder I] [LinearOrder J]

local instance parentCompletionInputsDecEqI : DecidableEq I := Classical.decEq _
local instance parentCompletionInputsDecEqJ : DecidableEq J := Classical.decEq _

/-- Actual crossing regularity is exactly the restricted-regularity input
accepted by the construction which completes all remaining hierarchy faces. -/
theorem RegularCells.parentPullback_on_crossing {P : Labeling V s a}
    {qold : Finset I → ℕ} {δ : ℕ → ℝ} (hP : RegularCells P qold δ)
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (d : Profile J s a) (p₀ : Profile I s a) (α : ℕ → ℝ)
    (hδ : ∀ j, 2 ≤ j → j ≤ s → 0 ≤ δ j)
    (hα : ∀ j, 2 ≤ j → j ≤ s → 0 < α j)
    (hα1 : ∀ j, 2 ≤ j → j ≤ s → α j ≤ 1)
    (hvolume : ∀ (p : Profile J s a) (X : Finset J)
      (hX : Set.InjOn τ (↑X : Set J)), 2 ≤ X.card → X.card ≤ s →
      (lowerDomain (relation (P.parentPullback τ ι d) p) X).Nonempty →
      α X.card *
        ((lowerDomain (relation P (profileOnParent τ X hX p p₀)) (X.image τ)).card : ℝ) ≤
          (lowerDomain (relation (P.parentPullback τ ι d) p) X).card) :
    RegularCellsOn (P.parentPullback τ ι d) (parentCrossingFamily τ)
      (fun X => qold (X.image τ)) (fun j => δ j / α j) := by
  intro p X hXK hX2 hXs hΩ
  exact hP.parentPullback_crossing τ ι d p₀ α hδ hα hα1 hvolume p X hX2 hXs
    ((mem_parentCrossingFamily τ X).mp hXK) hΩ

end SingletonTransfer.Regularity.ComplexPartition
