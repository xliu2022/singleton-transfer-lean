module

public import SingletonTransfer.Palette.DirectedGuardCatalogue
public import SingletonTransfer.Density.DirectedHomomorphism
public import SingletonTransfer.Density.DirectedJoinLower

/-! The catalogue product inherits the family's upper bound and its literal join obstruction's lower bound. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette.DirectedGuardCatalogue

theorem density_product_le_catalogue (F : FiniteDirectedFamily) (q n : ℕ) :
    DirectedDensity.density (fun _ : Unit => product F q n) ≤
      DirectedDensity.density (relation (F := F) (q := q) (n := n)) := by
  apply DirectedDensity.density_le_of_homs relation (fun _ : Unit => product F q n)
    relation_has_tuple relation_rainbow (fun _ => product_has_tuple F q n)
  intro i
  exact ⟨(),⟨evalHom relation i⟩⟩

universe u v
variable {ι : Type u} {C : ι → Type v}

theorem psi_le_density_product (Base : ∀ i, Palette 3 (C i))
    (hBase : ∀ i, (Base i).tuples.Nonempty) (F : FiniteDirectedFamily) (q n : ℕ)
    (hout : ¬ Nonempty (JoinPartition Base (product F q n) (Fin q))) :
    psi q (DirectedDensity.density Base) ≤
      DirectedDensity.density (fun _ : Unit => product F q n) :=
  DirectedDensity.psi_le_density_of_outside Base (fun _ : Unit => product F q n)
    hBase (fun _ => product_has_tuple F q n) q (fun _ => hout)

end SingletonTransfer.Palette.DirectedGuardCatalogue
