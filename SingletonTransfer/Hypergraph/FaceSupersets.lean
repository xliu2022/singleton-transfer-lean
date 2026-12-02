module

public import SingletonTransfer.Hypergraph.Faces
public import Mathlib.Data.Finset.Powerset

/-! # The exact number of fixed-order faces containing a specified face -/

@[expose] public section

namespace SingletonTransfer.Face

universe u

theorem card_supersets {A : Type u} [Fintype A] [DecidableEq A]
    (J : Finset A) (d : ℕ) (hJ : J.card ≤ d) :
    Fintype.card {e : Face d A // J ⊆ e.val} =
      (Fintype.card A - J.card).choose (d - J.card) := by
  classical
  let S := ((Finset.univ : Finset A).powersetCard d).filter (J ⊆ ·)
  let E : {e : Face d A // J ⊆ e.val} ≃ S :=
    { toFun := fun e => ⟨e.val.val, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, e.val.property⟩, e.property⟩⟩
      invFun := fun e => ⟨⟨e.val, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp e.property).1).2⟩,
        (Finset.mem_filter.mp e.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr E, Fintype.card_coe]
  exact (Finset.card_filter_powersetCard_subset J Finset.univ d (Finset.subset_univ _) hJ).trans
    (by rw [Finset.card_univ])

end SingletonTransfer.Face
