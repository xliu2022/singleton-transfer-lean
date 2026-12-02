module

public import SingletonTransfer.Regularity.CompleteComplexCounts

/-!
# Relative counts of actual lower domains

The proper nonempty subfaces of a fixed face form a downward-closed
pattern. Its outside fibers are all the same actual lower domain.
Consequently global complex counting gives the corresponding local count,
with no loss from the unused outside coordinates.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u}

/-- All proper nonempty subfaces of an actual index face. -/
def properFaces (X : Finset I) : Finset (Finset I) :=
  X.powerset.filter fun Y => 0 < Y.card ∧ Y.card < X.card

@[simp] theorem mem_properFaces (X Y : Finset I) :
    Y ∈ properFaces X ↔ Y ⊆ X ∧ 0 < Y.card ∧ Y.card < X.card := by
  simp only [properFaces, Finset.mem_filter, Finset.mem_powerset]

theorem properFaces_positive (X : Finset I) :
    ∀ Y ∈ properFaces X, 0 < Y.card :=
  fun Y hY => ((mem_properFaces X Y).mp hY).2.1

theorem properFaces_downClosed (X : Finset I) : DownClosed (properFaces X) := by
  intro Y hY Z hZY hZ
  obtain ⟨hYX, _, hcard⟩ := (mem_properFaces X Y).mp hY
  exact (mem_properFaces X Z).mpr
    ⟨hZY.trans hYX, hZ, (Finset.card_le_card hZY).trans_lt hcard⟩

theorem properFaces_subset_of_lower_conditions {H : Finset (Finset I)} {X : Finset I}
    (h : ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → Y ∈ H) :
    properFaces X ⊆ H := by
  intro Y hY
  obtain ⟨hYX, hYpos, hcard⟩ := (mem_properFaces X Y).mp hY
  exact h Y hYX hYpos hcard

/-- In a lower-rank pattern, the faces contained in a selected top face
are precisely its proper nonempty subfaces. -/
theorem filter_subset_eq_properFaces (H : Finset (Finset I)) (X : Finset I)
    (hpos : ∀ Y ∈ H, 0 < Y.card)
    (hrank : ∀ Y ∈ H, Y.card < X.card)
    (hfaces : ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → Y ∈ H) :
    H.filter (fun Y => Y ⊆ X) = properFaces X := by
  ext Y
  rw [Finset.mem_filter, mem_properFaces]
  constructor
  · rintro ⟨hY, hYX⟩
    exact ⟨hYX, hpos Y hY, hrank Y hY⟩
  · rintro ⟨hYX, hY, hcard⟩
    exact ⟨hfaces Y hYX hY hcard, hYX⟩

variable [DecidableEq I] [Fintype I] {V : I → Type v} [∀ i, Fintype (V i)]

/-- All outside choices leave exactly the same lower-domain fiber. -/
theorem fiber_globalDomain_properFaces
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (X : Finset I)
    (b : LocalVertices V (Finset.univ \ X)) :
    fiber (globalDomain R (properFaces X)) X b = lowerDomain R X := by
  ext a
  rw [mem_fiber, mem_globalDomain, mem_lowerDomain]
  constructor
  · intro ha Y hYX hY hcard
    have h := ha Y ((mem_properFaces X Y).mpr ⟨hYX, hY, hcard⟩)
    rwa [globalRestrict_joinGlobal_of_subset hYX] at h
  · intro ha Y hY
    obtain ⟨hYX, hYpos, hcard⟩ := (mem_properFaces X Y).mp hY
    rw [globalRestrict_joinGlobal_of_subset hYX]
    exact ha Y hYX hYpos hcard

/-- The exact outside multiplicity, also valid for empty vertex classes. -/
theorem card_globalDomain_properFaces
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (X : Finset I) :
    (globalDomain R (properFaces X)).card = (lowerDomain R X).card *
      Fintype.card (LocalVertices V (Finset.univ \ X)) := by
  rw [← sum_card_fiber (globalDomain R (properFaces X)) X]
  simp only [fiber_globalDomain_properFaces, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

end SingletonTransfer.Regularity.PartiteComplex

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- Relative lower-domain counts from regularity of the genuine subfaces. -/
theorem lowerDomain_relative_bounds
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (X : Finset I)
    (d δ : Finset I → ℝ) (ε : ℝ)
    (hd : ∀ Y ∈ properFaces X, d Y ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ Y ∈ properFaces X, 0 ≤ δ Y)
    (hreg : ∀ Y ∈ properFaces X, RegularOn (R Y) (lowerDomain R Y)
      (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I)) (d Y) (δ Y))
    (hbudget : (∑ Y ∈ properFaces X, δ Y) ≤ ε * ∏ Y ∈ properFaces X, d Y) :
    (1 - ε) * (∏ Y ∈ properFaces X, d Y) *
        (Fintype.card (LocalVertices V X) : ℝ) ≤ (lowerDomain R X).card ∧
      ((lowerDomain R X).card : ℝ) ≤ (1 + ε) *
        (∏ Y ∈ properFaces X, d Y) * (Fintype.card (LocalVertices V X) : ℝ) := by
  have h := card_globalDomain_relative_bounds R (properFaces X) d δ ε
    (properFaces_positive X) (properFaces_downClosed X) hd hδ hreg hbudget
  rw [card_globalDomain_properFaces, card_global_eq_mul (V := V) X,
    Nat.cast_mul, Nat.cast_mul] at h
  have hM : (0 : ℝ) < Fintype.card (LocalVertices V (Finset.univ \ X)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · apply (mul_le_mul_iff_left₀ hM).mp
    nlinarith only [h.1]
  · apply (mul_le_mul_iff_left₀ hM).mp
    nlinarith only [h.2]

end SingletonTransfer.Regularity.PartiteComplex
