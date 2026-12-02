module

public import SingletonTransfer.Theorems.DirectedCatalogueDensity
public import SingletonTransfer.Density.DirectedRationalFamily

/-! An actual single finite directed relation with exactly the rationally transformed density. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open DirectedGuardCatalogue

universe u v
variable {ι : Type u} [Fintype ι] [Nonempty ι]
  {C : ι → Type v} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]

theorem exists_directed_singleton (Base : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (Base i).Rainbow) (hF : ∀ i, (Base i).tuples.Nonempty)
    {q h : ℕ} (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    ∃ n : ℕ, ∃ P : Palette 3 (Fin n), P.Rainbow ∧ P.tuples.Nonempty ∧
      DirectedDensity.density (fun _ : Unit => P) = psi q (DirectedDensity.density Base) ∧
      ¬ Nonempty (JoinPartition Base P (Fin q)) := by
  classical
  let B := DirectedNormalization.transformedFamily Base hR hF q
  obtain ⟨hB,hBout⟩ := DirectedNormalization.transformedFamily_specification Base hR hF q
  obtain ⟨m,hprodR,hprodT,hden,hout⟩ :=
    exists_exact_product_order Base hR hF B hh hq hsize hB hBout
  exact exists_fin_directed_realization Base (product B q m) hprodR hprodT hden hout

end SingletonTransfer.Palette
