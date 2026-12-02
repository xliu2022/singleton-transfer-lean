module

public import SingletonTransfer.Density.DirectedTreeUpper
public import SingletonTransfer.Density.DirectedJoinLower
public import SingletonTransfer.Constructions.DirectedTreeObstruction

/-! The exact one-step rational density identity for the actual directed tree family. -/

@[expose] public section

namespace SingletonTransfer.DirectedTree

open Palette DirectedDensity

universe u
variable {f : ℕ} {ι : Type u}

theorem density_relation_le_psi_one (F : ι → Palette 3 (Fin f))
    (hF : ∀ i, (F i).tuples.Nonempty) :
    density (relation F) ≤ psi 1 (density F) := by
  apply density_le (fun σ => relation_has_tuple F σ hF)
  intro b hb
  by_contra hn
  obtain ⟨d,hd,hdb⟩ := exists_between (lt_of_not_ge hn)
  obtain ⟨N,_,hforce⟩ := exists_forcing_above_psi_one F hF hd (hdb.trans_le hb.2.1)
  obtain ⟨n,hn,G,hR,hfree,hG⟩ := hb.2.2 N
  obtain ⟨σ,hσ⟩ := hforce n hn G hR
    (hG.mono (mul_le_mul_of_nonneg_right hdb.le (Nat.cast_nonneg _)))
  exact hfree σ hσ

theorem density_relation_eq_psi_one (F : ι → Palette 3 (Fin f))
    (hF : ∀ i, (F i).tuples.Nonempty) :
    density (relation F) = psi 1 (density F) :=
  le_antisymm (density_relation_le_psi_one F hF)
    (psi_le_density_of_outside F (relation F) hF (fun σ => relation_has_tuple F σ hF) 1
      (no_joinPartition_one F))

end SingletonTransfer.DirectedTree
