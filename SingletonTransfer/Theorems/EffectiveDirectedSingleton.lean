module

public import SingletonTransfer.Density.EffectiveDirectedCatalogueUpper
public import SingletonTransfer.Palette.DirectedCatalogueSearch
public import SingletonTransfer.Density.DirectedCatalogueBounds
public import SingletonTransfer.Density.DirectedRationalFamily

/-! A complete executable directed singleton construction on finitely labelled input families. -/

@[expose] public section

namespace SingletonTransfer.FiniteVariableDirectedFamily

open Palette Palette.DirectedGuardCatalogue

def transformed (F : FiniteVariableDirectedFamily) (q : ℕ) : FiniteDirectedFamily :=
  DirectedTree.iterate F.normalize q

theorem transformed_density (F : FiniteVariableDirectedFamily) (q : ℕ) :
    DirectedDensity.density (F.transformed q).relation =
      psi q (DirectedDensity.density F.relation) := by
  rw [transformed, DirectedTree.density_iterate, density_normalize]

theorem transformed_outside (F : FiniteVariableDirectedFamily) (q : ℕ) :
    ∀ b, ¬ Nonempty (JoinPartition F.relation ((F.transformed q).relation b) (Fin q)) :=
  DirectedTree.no_joinPartition_iterate_of_embeddings F.relation F.normalize
    (fun j => ⟨j,⟨F.normalizeEmbedding j⟩⟩) q

theorem singleton_search_terminates (F : FiniteVariableDirectedFamily) (q h : ℕ)
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q) (hsize : ∀ i, F.order i ≤ h) :
    ∃ n, ObstructedCatalogueTest F.relation (F.transformed q) q
      (catalogueGuardBound (F.transformed q) q) n := by
  let : Nonempty (Fin F.size) := ⟨⟨0,F.size_pos⟩⟩
  let (i : Fin F.size) : Nonempty (Fin (F.order i)) := ⟨⟨0,F.order_pos i⟩⟩
  exact exists_obstructed_catalogue_order F.relation (F.transformed q) hh hq
    F.rainbow (fun i => by simpa only [Fintype.card_fin] using hsize i)
    (F.transformed_outside q) _

def singletonGuardOrder (F : FiniteVariableDirectedFamily) (q h : ℕ)
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q) (hsize : ∀ i, F.order i ≤ h) : ℕ :=
  firstObstructedCatalogueOrder F.relation (F.transformed q) q
    (catalogueGuardBound (F.transformed q) q) (F.singleton_search_terminates q h hh hq hsize)

theorem singletonGuardOrder_spec (F : FiniteVariableDirectedFamily) (q h : ℕ)
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q) (hsize : ∀ i, F.order i ≤ h) :
    ObstructedCatalogueTest F.relation (F.transformed q) q
      (catalogueGuardBound (F.transformed q) q) (F.singletonGuardOrder q h hh hq hsize) :=
  firstObstructedCatalogueOrder_spec _ _ _ _ _

theorem selectedProduct_spec (F : FiniteVariableDirectedFamily) (q h : ℕ)
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q) (hsize : ∀ i, F.order i ≤ h) :
    let P := product (F.transformed q) q (F.singletonGuardOrder q h hh hq hsize)
    P.Rainbow ∧ P.tuples.Nonempty ∧
      DirectedDensity.density (fun _ : Unit => P) = psi q (DirectedDensity.density F.relation) ∧
      ¬ Nonempty (JoinPartition F.relation P (Fin q)) := by
  classical
  let B := F.transformed q
  let n := F.singletonGuardOrder q h hh hq hsize
  obtain ⟨hM,hn,hout⟩ := F.singletonGuardOrder_spec q h hh hq hsize
  let : Nonempty (Index B q n) := index_nonempty B q n hn
  have hqpos : 1 ≤ q := by
    have hp : 1 ≤ 2^100*h^8 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact hp.trans hq
  have hbase : psi q 0 ≤ DirectedDensity.density B.relation := by
    rw [F.transformed_density]
    exact psi_mono q (DirectedDensity.density_nonneg F.has_tuple)
      (DirectedDensity.density_le_one F.has_tuple)
  refine ⟨product_rainbow B q n,product_has_tuple B q n,?_,hout⟩
  apply le_antisymm
  · exact ((density_product_le_catalogue B q n).trans
      (catalogueGuardBound_spec B q hqpos hbase n hM)).trans_eq (F.transformed_density q)
  · exact psi_le_density_product F.relation F.has_tuple B q n hout

def directedSingleton (F : FiniteVariableDirectedFamily) (q h : ℕ)
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q) (hsize : ∀ i, F.order i ≤ h) : FinitePalette 3 :=
  let B := F.transformed q
  let n := F.singletonGuardOrder q h hh hq hsize
  ⟨Fintype.card (Index B q n → Color B q n),
    (product B q n).image (MixedTree.encodedEquivFin (Index B q n → Color B q n))⟩

theorem directedSingleton_spec (F : FiniteVariableDirectedFamily) (q h : ℕ)
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q) (hsize : ∀ i, F.order i ≤ h) :
    let P := (F.directedSingleton q h hh hq hsize).palette
    P.Rainbow ∧ P.tuples.Nonempty ∧
      DirectedDensity.density (fun _ : Unit => P) = psi q (DirectedDensity.density F.relation) ∧
      ¬ Nonempty (JoinPartition F.relation P (Fin q)) := by
  classical
  let B := F.transformed q
  let n := F.singletonGuardOrder q h hh hq hsize
  let e := MixedTree.encodedEquivFin (Index B q n → Color B q n)
  obtain ⟨hR,hT,hden,hout⟩ := F.selectedProduct_spec q h hh hq hsize
  refine ⟨hR.image e.injective,hT.image _,?_,?_⟩
  · change DirectedDensity.density (fun _ : Unit => (product B q n).image e) = _
    rw [DirectedDensity.density_image (fun _ : Unit => product B q n) (fun _ => hT)
      (fun _ => e)]
    exact hden
  · rintro ⟨H⟩
    exact hout ⟨H.comap (imageEquivEmbedding (product B q n) e)⟩

end SingletonTransfer.FiniteVariableDirectedFamily
