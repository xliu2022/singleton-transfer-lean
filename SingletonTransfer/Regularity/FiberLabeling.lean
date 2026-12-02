module

public import SingletonTransfer.Regularity.RandomCellSplitEdits
public import Mathlib.Data.Set.Function

/-!
# Gluing labels defined separately on actual fibres

A point belongs to its own old label fibre. Labels chosen independently
on those fibres therefore assemble into one total label function. Every
resulting filtered fibre is exactly its original mapped finite cell.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {B : Type v} {C : Type w} [Fintype X]

/-- Assemble arbitrary fibrewise labels by using the actual old label of each point. -/
def glueFiberLabels (b : X → B) (χ : ∀ p, labelCell b p → C) : X → C :=
  fun x => χ (b x) ⟨x, (mem_labelCell b (b x) x).mpr rfl⟩

/-- On any old fibre the assembled function agrees with its assigned local function. -/
theorem glueFiberLabels_eq (b : X → B) (χ : ∀ p, labelCell b p → C)
    (p : B) (x : labelCell b p) : glueFiberLabels b χ x.val = χ p x := by
  rcases x with ⟨x, hx⟩
  have h : b x = p := (mem_labelCell b p x).mp hx
  subst p
  rfl

/-- A pair label records the old fibre and its new label exactly. -/
theorem labelCell_pair_eq_filter (b : X → B) (t : X → C) (p : B) (c : C) :
    labelCell (fun x => (b x, t x)) (p, c) =
      (labelCell b p).filter (fun x => t x = c) := by
  ext x
  simp only [mem_labelCell, Prod.mk.injEq, Finset.mem_filter]

omit [Fintype X] in
/-- Pairing with the new labels preserves every old label. -/
theorem pairLabels_factorsThrough (b : X → B) (t : X → C) :
    b.FactorsThrough (fun x => (b x, t x)) :=
  fun _ _ h => congrArg Prod.fst h

/-- Every new cell stays inside its old actual fibre. -/
theorem filter_labelCell_subset (b : X → B) (t : X → C) (p : B) (c : C) :
    (labelCell b p).filter (fun x => t x = c) ⊆ labelCell b p :=
  Finset.filter_subset _ _

/-- Different new labels give disjoint actual subsets of one old fibre. -/
theorem filter_labelCell_disjoint (b : X → B) (t : X → C) (p : B)
    {c d : C} (hcd : c ≠ d) :
    Disjoint ((labelCell b p).filter (fun x => t x = c))
      ((labelCell b p).filter (fun x => t x = d)) := by
  apply Finset.disjoint_left.mpr
  intro x hc hd
  exact hcd ((Finset.mem_filter.mp hc).2.symm.trans (Finset.mem_filter.mp hd).2)

/-- The new labels cover their old fibre without deleting any point. -/
theorem biUnion_filter_labelCell [Fintype C]
    (b : X → B) (t : X → C) (p : B) :
    Finset.univ.biUnion (fun c => (labelCell b p).filter (fun x => t x = c)) =
      labelCell b p :=
  Finset.biUnion_filter_eq_of_maps_to (fun _ _ => Finset.mem_univ _)

/-- The glued colour cell is precisely the original local split cell,
including when the old fibre is empty. -/
theorem filter_glueFiberLabels {q : ℕ} (b : X → B)
    (χ : ∀ p, labelCell b p → Fin q) (p : B) (c : Fin q) :
    (labelCell b p).filter (fun x => glueFiberLabels b χ x = c) =
      RandomSplit.cell (labelCell b p) (χ p) c := by
  ext x
  rw [Finset.mem_filter, RandomSplit.mem_cell]
  constructor
  · rintro ⟨hx, hc⟩
    exact ⟨hx, (glueFiberLabels_eq b χ p ⟨x, hx⟩).symm.trans hc⟩
  · rintro ⟨hx, hc⟩
    exact ⟨hx, (glueFiberLabels_eq b χ p ⟨x, hx⟩).trans hc⟩

/-- Exact local cardinality conditions survive gluing without a rounding loss. -/
theorem card_filter_glueFiberLabels {q : ℕ} (b : X → B)
    (χ : ∀ p, labelCell b p → Fin q) (n : B → Fin q → ℕ)
    (hsize : ∀ p c, (RandomSplit.cell (labelCell b p) (χ p) c).card = n p c)
    (p : B) (c : Fin q) :
    ((labelCell b p).filter (fun x => glueFiberLabels b χ x = c)).card = n p c := by
  rw [filter_glueFiberLabels]
  exact hsize p c

end SingletonTransfer.Regularity
