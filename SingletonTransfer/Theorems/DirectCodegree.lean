module

public import SingletonTransfer.Theorems.DirectLower
public import SingletonTransfer.Theorems.DirectUpper

/-!
# The rational transformation for the direct construction

This module proves the complete transfer identity for the asymptotic codegree
threshold defined in `Density.Codegree`. The construction is the literal
`D_q(F)` of Theorem 4.25, and the partition obstruction is unconditional.
The separate sampling module is responsible for the bridge to extremal limits.
-/

@[expose] public section

namespace SingletonTransfer.Direct

open ThreeGraph CodegreeDensity

universe u
variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The direct codegree transfer identity, including the base case `q = 0`. -/
theorem density_direct_eq (F : ThreeGraph V) (q : ℕ) (hF : F.edges.Nonempty) :
    density (graph F q) = psi q (density F) := by
  induction q with
  | zero =>
    simp only [graph_zero, psi_zero]
    rfl
  | succ q ih =>
    apply le_antisymm
    · have hC := graph_edges_nonempty F q hF
      have hFC : density F ≤ density (graph F q) := by
        rw [ih]
        exact le_psi q (density_le_one hF)
      calc
        density (graph F (q+1)) = density (gadget F (graph F q) (q+2)) := rfl
        _ ≤ psi 1 (density (graph F q)) :=
          density_gadget_le F (graph F q) hF hC hFC (q+2) (by omega)
        _ = psi (q+1) (density F) := by rw [ih, ← psi_succ q (density_le_one hF)]
    · exact direct_density_lower F (q+1) hF

/-- The identity and the structural obstruction, with their paper quantifiers. -/
theorem direct_codegree_transfer (F : ThreeGraph V) (q : ℕ) (hF : F.edges.Nonempty) :
    density (graph F q) = psi q (density F) ∧
      ¬ Nonempty (JoinPartition F (graph F q) (Fin q)) := by
  refine ⟨density_direct_eq F q hF, ?_⟩
  rintro ⟨P⟩
  exact (no_joinPartition F q (Fin q) (Fintype.card_fin q)).false P

end SingletonTransfer.Direct
