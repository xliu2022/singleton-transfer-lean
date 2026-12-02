module

public import SingletonTransfer.Regularity.SmallCellBudgets

/-!
# Combining irregular and small fine cells

A good fine label has the requested actual volume and is regular for every
source colour. Every other actual point lies either in a small fine cell
or in a per-colour irregular assignment set. Counting this finite union
gives the exceptional mass budget used by coarse colour rebalancing.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {X : Type u} {B : Type v} [Fintype X] [DecidableEq X] [Fintype B] {c : ℕ}

/-- Actual points whose fine cell is irregular for one source colour.
The test family may depend on the fine label. -/
def irregularCellAssignments (fine : X → B) (f : X → Fin c)
    (test : B → Finset X → Prop) (δ : ℝ) (j : Fin c) : Finset X :=
  Finset.univ.filter fun x =>
    ¬ RegularOn (labelCell f j) (labelCell fine (fine x)) (test (fine x))
      (relativeDensity (labelCell f j) (labelCell fine (fine x))) δ

/-- Fine labels with sufficient actual volume and all source colours regular. -/
def regularLargeLabelCells (fine : X → B) (f : X → Fin c)
    (test : B → Finset X → Prop) (δ ρfine : ℝ) (N : ℕ) : Finset B :=
  Finset.univ.filter fun β =>
    ρfine * N ≤ ((labelCell fine β).card : ℝ) ∧
      ∀ j, RegularOn (labelCell f j) (labelCell fine β) (test β)
        (relativeDensity (labelCell f j) (labelCell fine β)) δ

@[simp] theorem mem_regularLargeLabelCells (fine : X → B) (f : X → Fin c)
    (test : B → Finset X → Prop) (δ ρfine : ℝ) (N : ℕ) (β : B) :
    β ∈ regularLargeLabelCells fine f test δ ρfine N ↔
      ρfine * N ≤ ((labelCell fine β).card : ℝ) ∧
        ∀ j, RegularOn (labelCell f j) (labelCell fine β) (test β)
          (relativeDensity (labelCell f j) (labelCell fine β)) δ := by
  simp only [regularLargeLabelCells, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Per-colour irregular mass and small-cell mass jointly control the
actual points outside the regular large fine cells. Empty spaces, zero
thresholds, and unused labels are all retained in the count. -/
theorem card_outside_regularLargeLabelCells_le
    (fine : X → B) (f : X → Fin c) (test : B → Finset X → Prop)
    {δ ρfine : ℝ} {N L : ℕ} (hδ : 0 ≤ δ) (hρfine : 0 ≤ ρfine)
    (hlabels : Fintype.card B ≤ L)
    (hbad : ∀ j, ((irregularCellAssignments fine f test δ j).card : ℝ) ≤ δ * N) :
    ((Finset.univ.filter fun x =>
      fine x ∉ regularLargeLabelCells fine f test δ ρfine N).card : ℝ) ≤
        ((c : ℝ) * δ + (L : ℝ) * ρfine) * N := by
  classical
  let bad := irregularCellAssignments fine f test δ
  let J : Finset (Fin c) := Finset.univ.filter fun j => (bad j).Nonempty
  let small := smallCellAssignments fine (ρfine * N)
  let outside : Finset X := Finset.univ.filter fun x =>
    fine x ∉ regularLargeLabelCells fine f test δ ρfine N
  have hsubset : outside ⊆ small ∪ J.biUnion bad := by
    intro x hx
    have hout := (Finset.mem_filter.mp hx).2
    by_cases hlarge : ρfine * N ≤ ((labelCell fine (fine x)).card : ℝ)
    · have hnot : ¬ ∀ j, RegularOn (labelCell f j) (labelCell fine (fine x))
          (test (fine x)) (relativeDensity (labelCell f j) (labelCell fine (fine x))) δ := by
        intro hregular
        exact hout ((mem_regularLargeLabelCells fine f test δ ρfine N (fine x)).mpr
          ⟨hlarge, hregular⟩)
      obtain ⟨j, hj⟩ := not_forall.mp hnot
      have hxj : x ∈ bad j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxj⟩⟩, hxj⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lt_of_not_ge hlarge).le⟩)
  have hcardNat : outside.card ≤ small.card + ∑ j ∈ J, (bad j).card :=
    (Finset.card_le_card hsubset).trans
      ((Finset.card_union_le small (J.biUnion bad)).trans
        (Nat.add_le_add le_rfl Finset.card_biUnion_le))
  have hcard : (outside.card : ℝ) ≤ small.card + ∑ j ∈ J, ((bad j).card : ℝ) := by
    exact_mod_cast hcardNat
  have hbadSum : (∑ j ∈ J, ((bad j).card : ℝ)) ≤ (c : ℝ) * (δ * N) := by
    calc
      _ ≤ ∑ _j ∈ J, δ * N := Finset.sum_le_sum fun j _ => hbad j
      _ ≤ ∑ _j : Fin c, δ * N :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
          (fun _ _ _ => mul_nonneg hδ (Nat.cast_nonneg N))
      _ = _ := by simp
  have hsmall : (small.card : ℝ) ≤ (L : ℝ) * (ρfine * N) :=
    (card_smallCellAssignments_le fine (mul_nonneg hρfine (Nat.cast_nonneg N))).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlabels)
        (mul_nonneg hρfine (Nat.cast_nonneg N)))
  change (outside.card : ℝ) ≤ _
  calc
    _ ≤ small.card + ∑ j ∈ J, ((bad j).card : ℝ) := hcard
    _ ≤ (L : ℝ) * (ρfine * N) + (c : ℝ) * (δ * N) := add_le_add hsmall hbadSum
    _ = _ := by ring

/-- The same global exceptional budget applies inside any actual coarse
ambient, in the filter form used by exceptional colour rebalancing. -/
theorem card_filter_outside_regularLargeLabelCells_le
    (fine : X → B) (f : X → Fin c) (test : B → Finset X → Prop) (Ω : Finset X)
    {δ ρfine : ℝ} {N L : ℕ} (hδ : 0 ≤ δ) (hρfine : 0 ≤ ρfine)
    (hlabels : Fintype.card B ≤ L)
    (hbad : ∀ j, ((irregularCellAssignments fine f test δ j).card : ℝ) ≤ δ * N) :
    ((Ω.filter fun x => fine x ∉ regularLargeLabelCells fine f test δ ρfine N).card : ℝ) ≤
      ((c : ℝ) * δ + (L : ℝ) * ρfine) * N := by
  have hsubset : (Ω.filter fun x =>
      fine x ∉ regularLargeLabelCells fine f test δ ρfine N) ⊆
      (Finset.univ.filter fun x =>
        fine x ∉ regularLargeLabelCells fine f test δ ρfine N) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsubset)).trans
    (card_outside_regularLargeLabelCells_le fine f test hδ hρfine hlabels hbad)

end SingletonTransfer.Regularity
