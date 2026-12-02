module

public import SingletonTransfer.Weighted.TothDecomposition

/-! # The proved binary product invariant behind Tóth's graph tensor theorem -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.GraphExpansion

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y]

theorem Expansion.product {G : X → X → Prop} {H : Y → Y → Prop} {b : ℝ}
    (hG : Expansion G b) (hH : Expansion H b) (hb : 1 ≤ b)
    (hGs : Std.Symm G) (hHs : Std.Symm H) : Expansion (SingletonTransfer.GraphExpansion.product G H) b := by
  intro U hind
  have hleft := hG.left (separated G U) (separated_left_independent G U)
  have hright := hH.right (joined G U ∪ excess G H U)
    (joined_excess_right_independent G H U hHs hind)
  have hsplit : ((separated G U).card : ℝ) + (joined G U).card = U.card := by
    rw [← Nat.cast_add, ← Finset.card_union_of_disjoint (separated_disjoint_joined G U),
      separated_union_joined]
  have hsplitScale := congrArg (fun z : ℝ => b * z) hsplit
  have hfirst : ((firstNeighborhood G H U).card : ℝ) +
      (excess G H U).card = (leftNeighbors G (separated G U)).card := by
    exact_mod_cast Finset.card_inter_add_card_sdiff (leftNeighbors G (separated G U))
      (neighbors (SingletonTransfer.GraphExpansion.product G H) U)
  have hsecond : ((joined G U ∪ excess G H U).card : ℝ) =
      (joined G U).card + (excess G H U).card := by
    rw [Finset.card_union_of_disjoint (joined_disjoint_excess G H U hGs), Nat.cast_add]
  rw [hsecond] at hright
  have hsub : firstNeighborhood G H U ∪ secondNeighborhood G H U ⊆
      neighbors (SingletonTransfer.GraphExpansion.product G H) U :=
    Finset.union_subset (firstNeighborhood_subset G H U) (secondNeighborhood_subset G H U)
  have htotal : ((firstNeighborhood G H U).card : ℝ) +
      (secondNeighborhood G H U).card ≤ (neighbors (SingletonTransfer.GraphExpansion.product G H) U).card := by
    rw [← Nat.cast_add, ← Finset.card_union_of_disjoint (first_second_disjoint G H U hGs hHs hind)]
    exact_mod_cast Finset.card_le_card hsub
  change _ ≤ ((secondNeighborhood G H U).card : ℝ) at hright
  have hsurplus := mul_nonneg (sub_nonneg.mpr hb)
    (Nat.cast_nonneg (excess G H U).card : (0 : ℝ) ≤ _)
  nlinarith

theorem Expansion.independent_mass_le {G : X → X → Prop} {b r : ℝ}
    (hG : Expansion G b) (hr : 0 ≤ r) (hbr : r * (b + 1) = 1)
    {U : Finset X} (hind : Independent G U) :
    (U.card : ℝ) ≤ r * Fintype.card X := by
  have hbound := hG U hind
  have htotal : (U.card : ℝ) + (neighbors G U).card ≤ Fintype.card X := by
    exact_mod_cast hind.card_add_neighbors_le
  have hcombined : (b + 1) * U.card ≤ (Fintype.card X : ℝ) := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hcombined hr
  calc
    (U.card : ℝ) = (r * (b + 1)) * U.card := by rw [hbr, one_mul]
    _ ≤ _ := by simpa only [mul_assoc] using hh

end SingletonTransfer.GraphExpansion
