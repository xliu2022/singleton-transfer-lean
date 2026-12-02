module

public import SingletonTransfer.Theorems.DirectedCatalogueObstruction
public import SingletonTransfer.Palette.JoinPartitionDecision
public import Mathlib.Data.Nat.Find

/-! A terminating, finite decision search for an obstructed actual catalogue product. -/

@[expose] public section

namespace SingletonTransfer.Palette.DirectedGuardCatalogue

universe u v
variable {ι : Type u} [Fintype ι] {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

def ObstructedCatalogueTest (Base : ∀ i, Palette 3 (C i))
    (B : FiniteDirectedFamily) (q M n : ℕ) : Prop :=
  M ≤ n ∧ 2*q+1 ≤ n ∧ ¬ Nonempty (JoinPartition Base (product B q n) (Fin q))

instance (Base : ∀ i, Palette 3 (C i)) (B : FiniteDirectedFamily) (q M n : ℕ) :
    Decidable (ObstructedCatalogueTest Base B q M n) := by
  unfold ObstructedCatalogueTest
  infer_instance

omit [Fintype ι] [∀ i, DecidableEq (C i)] in
theorem exists_obstructed_catalogue_order [Nonempty ι] [∀ i, Nonempty (C i)]
    (Base : ∀ i, Palette 3 (C i)) (B : FiniteDirectedFamily) {q h : ℕ}
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q)
    (hR : ∀ i, (Base i).Rainbow) (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hBout : ∀ b, ¬ Nonempty (JoinPartition Base (B.relation b) (Fin q)))
    (M : ℕ) : ∃ n, ObstructedCatalogueTest Base B q M n := by
  obtain ⟨N,_,hout⟩ := exists_product_obstruction_order Base B hh hq hR hsize hBout
  let n := max N (max M (2*q+1))
  refine ⟨n,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),?_⟩
  exact (hout n (le_max_left _ _)).2.2

def firstObstructedCatalogueOrder (Base : ∀ i, Palette 3 (C i))
    (B : FiniteDirectedFamily) (q M : ℕ)
    (h : ∃ n, ObstructedCatalogueTest Base B q M n) : ℕ := Nat.find h

theorem firstObstructedCatalogueOrder_spec (Base : ∀ i, Palette 3 (C i))
    (B : FiniteDirectedFamily) (q M : ℕ)
    (h : ∃ n, ObstructedCatalogueTest Base B q M n) :
    ObstructedCatalogueTest Base B q M (firstObstructedCatalogueOrder Base B q M h) :=
  Nat.find_spec h

end SingletonTransfer.Palette.DirectedGuardCatalogue
