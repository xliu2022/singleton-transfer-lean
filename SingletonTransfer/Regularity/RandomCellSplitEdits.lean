module

public import SingletonTransfer.Regularity.RandomCellSplitSets
public import SingletonTransfer.Regularity.LabelEditBounds

/-!
# Transferring actual split counts through label rebalancing

The subtype label fibers and their mapped ambient cells have identical
cardinalities. Rebalancing labels therefore changes every ambient test
count by at most the number of labels actually changed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open scoped symmDiff

universe u

variable {X : Type u} [DecidableEq X] {q : ℕ}

omit [DecidableEq X] in
theorem card_cell_labelCell (E : Finset X) (χ : E → Fin q) (c : Fin q) :
    (cell E χ c).card = (labelCell χ c).card := by
  rw [cell, Finset.card_map]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_labelCell]

theorem card_cell_inter_labelCell (E B : Finset X) (χ : E → Fin q) (c : Fin q) :
    (cell E χ c ∩ B).card = (labelCell χ c ∩ restrictedTest E B).card := by
  rw [← map_filtered_restrictedTest E B χ c, Finset.card_map]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, mem_labelCell, and_comm]

/-- The sharper local bound counts only changed source labels in the test. -/
theorem abs_cell_inter_card_sub_le_local (E B : Finset X)
    (f g : E → Fin q) (c : Fin q) :
    |((cell E f c ∩ B).card : ℝ) - (cell E g c ∩ B).card| ≤
      (changedLabels f g ∩ restrictedTest E B).card := by
  rw [card_cell_inter_labelCell E B f c, card_cell_inter_labelCell E B g c]
  exact abs_labelCell_inter_card_sub_le f g c (restrictedTest E B)

/-- One global changed-label bound simultaneously controls every test and colour. -/
theorem abs_cell_inter_card_sub_le (E B : Finset X)
    (f g : E → Fin q) (c : Fin q) :
    |((cell E f c ∩ B).card : ℝ) - (cell E g c ∩ B).card| ≤
      (Finset.univ.filter fun x : E => f x ≠ g x).card := by
  have heq : (Finset.univ.filter fun x : E => f x ≠ g x) = changedLabels f g := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_changedLabels]
  rw [heq]
  refine (abs_cell_inter_card_sub_le_local E B f g c).trans ?_
  exact_mod_cast Finset.card_le_card
    (Finset.inter_subset_left : changedLabels f g ∩ restrictedTest E B ⊆ changedLabels f g)

/-- The actual ambient symmetric difference has the same edit bound. -/
theorem cell_symmDiff_card_le (E : Finset X) (f g : E → Fin q) (c : Fin q) :
    (cell E f c ∆ cell E g c).card ≤
      (Finset.univ.filter fun x : E => f x ≠ g x).card := by
  have heq : cell E f c ∆ cell E g c =
      (labelCell f c ∆ labelCell g c).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext x
    simp only [Finset.mem_symmDiff, mem_cell, Finset.mem_map,
      Function.Embedding.coeFn_mk, mem_labelCell]
    constructor
    · rintro (⟨⟨hx, hf⟩, hg⟩ | ⟨⟨hx, hg⟩, hf⟩)
      · exact ⟨⟨x, hx⟩, Or.inl ⟨hf, fun hc => hg ⟨hx, hc⟩⟩, rfl⟩
      · exact ⟨⟨x, hx⟩, Or.inr ⟨hg, fun hc => hf ⟨hx, hc⟩⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases hy with ⟨hf, hg⟩ | ⟨hg, hf⟩
      · exact Or.inl ⟨⟨y.property, hf⟩, by rintro ⟨_, hc⟩; exact hg hc⟩
      · exact Or.inr ⟨⟨y.property, hg⟩, by rintro ⟨_, hc⟩; exact hf hc⟩
  rw [heq, Finset.card_map]
  have hchanged : (Finset.univ.filter fun x : E => f x ≠ g x) = changedLabels f g := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_changedLabels]
  rw [hchanged]
  exact Finset.card_le_card (labelCell_symmDiff_subset_changedLabels f g c)

end SingletonTransfer.Regularity.RandomSplit
