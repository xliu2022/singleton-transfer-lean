module

public import SingletonTransfer.Theorems.DirectedCatalogueObstruction
public import SingletonTransfer.Density.DirectedCatalogueUpper
public import SingletonTransfer.Density.DirectedCatalogueBounds

/-! Exact density of the actual finite directed guard product. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette.DirectedGuardCatalogue

universe u v w
variable {ι : Type u} [Nonempty ι]
  {C : ι → Type v} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]

theorem exists_exact_product_order (Base : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (Base i).Rainbow) (hF : ∀ i, (Base i).tuples.Nonempty)
    (B : FiniteDirectedFamily) {q h : ℕ} (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hB : DirectedDensity.density B.relation = psi q (DirectedDensity.density Base))
    (hBout : ∀ b, ¬ Nonempty (JoinPartition Base (B.relation b) (Fin q))) :
    ∃ m : ℕ, (product B q m).Rainbow ∧ (product B q m).tuples.Nonempty ∧
      DirectedDensity.density (fun _ : Unit => product B q m) =
        psi q (DirectedDensity.density Base) ∧
      ¬ Nonempty (JoinPartition Base (product B q m) (Fin q)) := by
  classical
  have hqpos : 1 ≤ q := by
    have hp : 1 ≤ 2^100*h^8 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact hp.trans hq
  have hbase : psi q 0 ≤ DirectedDensity.density B.relation := by
    rw [hB]
    exact psi_mono q (DirectedDensity.density_nonneg hF) (DirectedDensity.density_le_one hF)
  obtain ⟨N,_,hout⟩ := exists_product_obstruction_order Base B hh hq hR hsize hBout
  obtain ⟨M,_,hupper⟩ := exists_catalogue_upper_order B q hqpos hbase
  let m := max N M
  obtain ⟨hprodR,hprodT,hprodOut⟩ := hout m (le_max_left _ _)
  refine ⟨m,hprodR,hprodT,?_,hprodOut⟩
  apply le_antisymm
  · exact ((density_product_le_catalogue B q m).trans (hupper m (le_max_right _ _))).trans_eq hB
  · exact psi_le_density_product Base hF B q m hprodOut

end SingletonTransfer.Palette.DirectedGuardCatalogue

namespace SingletonTransfer.Palette

universe u v w
variable {ι : Type u} {C : ι → Type v} {X : Type w} [Fintype X]

theorem exists_fin_directed_realization (Base : ∀ i, Palette 3 (C i))
    (P : Palette 3 X) {q : ℕ} {d : ℝ} (hR : P.Rainbow) (hT : P.tuples.Nonempty)
    (hden : DirectedDensity.density (fun _ : Unit => P) = d)
    (hout : ¬ Nonempty (JoinPartition Base P (Fin q))) :
    ∃ n : ℕ, ∃ Q : Palette 3 (Fin n), Q.Rainbow ∧ Q.tuples.Nonempty ∧
      DirectedDensity.density (fun _ : Unit => Q) = d ∧
      ¬ Nonempty (JoinPartition Base Q (Fin q)) := by
  classical
  let e := Fintype.equivFin X
  refine ⟨Fintype.card X,P.image e,hR.image e.injective,hT.image _,?_,?_⟩
  · rw [DirectedDensity.density_image (fun _ : Unit => P) (fun _ => hT) (fun _ => e)]
    exact hden
  · rintro ⟨H⟩
    exact hout ⟨H.comap (imageEquivEmbedding P e)⟩

end SingletonTransfer.Palette
