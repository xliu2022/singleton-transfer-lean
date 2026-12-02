module

public import SingletonTransfer.Regularity.AssignmentFibers
public import Mathlib.Data.Finset.Max

/-!
# Actual domains of finite partite complexes

The pattern consists of nonempty faces and is closed under taking nonempty
subfaces. Each face has an actual finite relation. The lower domain of a
face imposes every proper nonempty subface relation. Deleting a largest
face preserves the pattern and leaves all of that face's lower conditions.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [DecidableEq I]

/-- A finite face pattern closed under taking nonempty subfaces. -/
def DownClosed (H : Finset (Finset I)) : Prop :=
  ∀ X ∈ H, ∀ Y, Y ⊆ X → 0 < Y.card → Y ∈ H

omit [DecidableEq I] in
@[simp] theorem downClosed_empty : DownClosed (∅ : Finset (Finset I)) := by
  intro X hX
  exact False.elim (Finset.notMem_empty X hX)

/-- No other face contains a face of maximum cardinality. -/
theorem not_subset_of_max_card_mem_erase (H : Finset (Finset I)) (X : Finset I)
    (hmax : ∀ Y ∈ H, Y.card ≤ X.card) {Y : Finset I} (hY : Y ∈ H.erase X) :
    ¬ X ⊆ Y := by
  intro hXY
  have hYX : Y = X := (Finset.eq_of_subset_of_card_le hXY
    (hmax Y (Finset.mem_erase.mp hY).2)).symm
  exact (Finset.mem_erase.mp hY).1 hYX

/-- Deleting a face of maximum size leaves a downward-closed pattern. -/
theorem DownClosed.erase_max {H : Finset (Finset I)} (hH : DownClosed H)
    (X : Finset I) (hmax : ∀ Y ∈ H, Y.card ≤ X.card) :
    DownClosed (H.erase X) := by
  intro Y hY Z hZY hZ
  apply Finset.mem_erase.mpr
  refine ⟨?_, hH Y (Finset.mem_erase.mp hY).2 Z hZY hZ⟩
  intro hZX
  subst Z
  exact not_subset_of_max_card_mem_erase H X hmax hY hZY

/-- Every proper nonempty subface survives removal of the face itself. -/
theorem DownClosed.proper_mem_erase {H : Finset (Finset I)} (hH : DownClosed H)
    {X : Finset I} (hX : X ∈ H) {Y : Finset I} (hYX : Y ⊆ X)
    (hY : 0 < Y.card) (hcard : Y.card < X.card) : Y ∈ H.erase X := by
  refine Finset.mem_erase.mpr ⟨?_, hH X hX Y hYX hY⟩
  intro he
  subst Y
  exact (lt_irrefl _ hcard)

variable {V : I → Type v} [∀ i, Fintype (V i)]

/-- Actual assignments satisfying all proper nonempty subface relations. -/
def lowerDomain (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (X : Finset I) :
    Finset (LocalVertices V X) :=
  Finset.univ.filter fun a =>
    ∀ Y : Finset I, ∀ hYX : Y ⊆ X, 0 < Y.card → Y.card < X.card →
      LocalVertices.restrict hYX a ∈ R Y

@[simp] theorem mem_lowerDomain
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (X : Finset I)
    (a : LocalVertices V X) :
    a ∈ lowerDomain R X ↔
      ∀ Y : Finset I, ∀ hYX : Y ⊆ X, 0 < Y.card → Y.card < X.card →
        LocalVertices.restrict hYX a ∈ R Y := by
  simp only [lowerDomain, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The zero- and one-vertex lower domains impose no conditions. -/
theorem lowerDomain_eq_univ_of_card_le_one
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) {X : Finset I}
    (hX : X.card ≤ 1) : lowerDomain R X = Finset.univ := by
  ext a
  simp only [mem_lowerDomain, Finset.mem_univ, iff_true]
  intro Y _ hY hYX
  omega

theorem lowerDomain_mono
    {R S : ∀ Y : Finset I, Finset (LocalVertices V Y)}
    (hRS : ∀ Y, R Y ⊆ S Y) (X : Finset I) :
    lowerDomain R X ⊆ lowerDomain S X := by
  intro a ha
  exact (mem_lowerDomain S X a).mpr fun Y hYX hY hcard =>
    hRS Y ((mem_lowerDomain R X a).mp ha Y hYX hY hcard)

variable [Fintype I]

/-- A global assignment satisfying all lower conditions restricts into
the actual lower domain of the selected face. -/
theorem globalRestrict_mem_lowerDomain
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (H : Finset (Finset I)) (X : Finset I)
    (hfaces : ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → Y ∈ H)
    {a : ∀ i, V i} (ha : a ∈ LocalVertices.globalDomain R H) :
    LocalVertices.globalRestrict a X ∈ lowerDomain R X := by
  apply (mem_lowerDomain R X _).mpr
  intro Y hYX hY hcard
  rw [LocalVertices.restrict_globalRestrict]
  exact (LocalVertices.mem_globalDomain R H a).mp ha Y (hfaces Y hYX hY hcard)

/-- Each outside fiber retains all actual lower conditions. -/
theorem fiber_subset_lowerDomain
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (H : Finset (Finset I)) (X : Finset I)
    (hfaces : ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → Y ∈ H)
    (b : LocalVertices V (Finset.univ \ X)) :
    LocalVertices.fiber (LocalVertices.globalDomain R H) X b ⊆ lowerDomain R X := by
  intro a ha
  apply (mem_lowerDomain R X a).mpr
  intro Y hYX hY hcard
  exact LocalVertices.fiber_globalDomain_restrict_mem R H
    (hfaces Y hYX hY hcard) hYX b ha

/-- In particular, removing one face leaves its whole lower domain intact. -/
theorem DownClosed.fiber_erase_subset_lowerDomain
    {H : Finset (Finset I)} (hH : DownClosed H)
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    {X : Finset I} (hX : X ∈ H)
    (b : LocalVertices V (Finset.univ \ X)) :
    LocalVertices.fiber (LocalVertices.globalDomain R (H.erase X)) X b ⊆ lowerDomain R X :=
  fiber_subset_lowerDomain R (H.erase X) X
    (fun _ hYX hY hcard => hH.proper_mem_erase hX hYX hY hcard) b

end SingletonTransfer.Regularity.PartiteComplex
