module

public import SingletonTransfer.Theorems.DirectedGuardedSelector
public import SingletonTransfer.Palette.DirectedCatalogueNonempty
public import SingletonTransfer.Palette.ProductReindexEmbedding

/-! The actual finite guard-catalogue product lies outside the original directed join class. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette.DirectedGuardCatalogue

universe u v
variable {κ : Type u} [Nonempty κ] {C : κ → Type v}
  [∀ a, Fintype (C a)] [∀ a, Nonempty (C a)]

theorem exists_product_obstruction_order (Base : ∀ a, Palette 3 (C a))
    (F : FiniteDirectedFamily) {q h : ℕ} (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q)
    (hBase : ∀ a, (Base a).Rainbow) (horder : ∀ a, Fintype.card (C a) ≤ h)
    (hout : ∀ b, ¬ Nonempty (JoinPartition Base (F.relation b) (Fin q))) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      (product F q n).Rainbow ∧ (product F q n).tuples.Nonempty ∧
      ¬ Nonempty (JoinPartition Base (product F q n) (Fin q)) := by
  classical
  obtain ⟨N₀,hN₀,hselect⟩ := exists_directed_guarded_selector_order Base hh hq hBase horder
  refine ⟨max N₀ (2*q+1),hN₀.trans_le (le_max_left _ _),?_⟩
  intro n hn
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hnq : 2*q+1 ≤ n := (le_max_right _ _).trans hn
  let instIndex : Nonempty (Index F q n) := index_nonempty F q n hnq
  refine ⟨product_rainbow F q n,product_has_tuple F q n,?_⟩
  rintro ⟨H⟩
  let e : Index F q n ≃ Fin (Fintype.card (Index F q n)) := MixedTree.encodedEquivFin _
  let instFin : Nonempty (Fin (Fintype.card (Index F q n))) := ⟨⟨0,Fintype.card_pos⟩⟩
  let H' := H.comap (productReindexEmbedding relation e)
  obtain ⟨j,hj⟩ := hselect n hn₀ (Fintype.card (Index F q n))
    (fun _ => Color F q n) (fun _ => Fin F.order)
    (fun j => relation (e.symm j)) (fun j => F.relation (e.symm j).1)
    (fun _ => guardEmbedding F q n) (fun j => relation_rainbow (e.symm j))
    (fun j => relation_guard (e.symm j)) (fun j => ⟨coreEmbedding (e.symm j)⟩) ⟨H'⟩
  exact hout (e.symm j).1 hj

end SingletonTransfer.Palette.DirectedGuardCatalogue
