module

public import SingletonTransfer.Palette.ClassCapacity
public import SingletonTransfer.Palette.RandomHom

/-!
# A strict gap for deficient capacities

A single finite rainbow member of the forbidden family supplies a quantitative
gap that holds uniformly over every finite deficient palette. The same bound
therefore applies to the symmetric rainbow subclass.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v
variable {k : ℕ} {ι : Type u} {W : ι → Type v}

/-- One forbidden rainbow member bounds the capacity of the whole deficient
class. -/
theorem deficientCapacity_le_one_sub_inv_card (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) (i : ι) [Fintype (W i)]
    (hR : (A i).Rainbow) :
    deficientCapacity A ≤ 1 - 1 / ((A i).tuples.card : ℝ) := by
  exact FinitePalette.capacity_le (deficientModels_nonempty A hA)
    (fun _ hP => (hP i).lagrangian_le_one_sub_inv_card hR (hA i))

/-- The general deficient capacity is strictly below one. -/
theorem deficientCapacity_lt_one (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) (i : ι) [Fintype (W i)]
    (hR : (A i).Rainbow) : deficientCapacity A < 1 := by
  have hm : (0 : ℝ) < (A i).tuples.card := by exact_mod_cast (hA i).card_pos
  exact (deficientCapacity_le_one_sub_inv_card A hA i hR).trans_lt
    (sub_lt_self _ (one_div_pos.mpr hm))

/-- The same forbidden member bounds the capacity of symmetric rainbow data. -/
theorem ordinaryDeficientCapacity_le_one_sub_inv_card (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) (i : ι) [Fintype (W i)]
    (hR : (A i).Rainbow) :
    ordinaryDeficientCapacity A ≤ 1 - 1 / ((A i).tuples.card : ℝ) := by
  exact FinitePalette.capacity_le (ordinaryDeficientModels_nonempty A hA)
    (fun _ hP => (hP.1 i).lagrangian_le_one_sub_inv_card hR (hA i))

/-- The ordinary deficient capacity is strictly below one. -/
theorem ordinaryDeficientCapacity_lt_one (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) (i : ι) [Fintype (W i)]
    (hR : (A i).Rainbow) : ordinaryDeficientCapacity A < 1 := by
  have hm : (0 : ℝ) < (A i).tuples.card := by exact_mod_cast (hA i).card_pos
  exact (ordinaryDeficientCapacity_le_one_sub_inv_card A hA i hR).trans_lt
    (sub_lt_self _ (one_div_pos.mpr hm))

end SingletonTransfer.Palette
