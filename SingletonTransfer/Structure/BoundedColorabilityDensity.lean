module

public import SingletonTransfer.Structure.BoundedColorabilitySupport

/-!
# The exact density of a bounded non-colorability family

The finite pair-covered support proof bounds every hom-free Lagrangian.
The already proved removal and capacity identity converts this bound into
the ordinary Turán density, while actual template blowups give equality.
No representation, stability, or symmetrization conclusion is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.BoundedColorability

open KGraph Palette

attribute [local instance] Classical.propDecidable

/-- The ordinary density is exactly the actual template Lagrangian. -/
theorem density_family {m : ℕ} (T : KGraph 3 (Fin m)) (hm : 0 < m) :
    OrdinaryDensity.density (family T) = lagrangian T.toPalette := by
  apply le_antisymm
  · rw [density_eq_sSup_homFreeLagrangians (family T) (family_edges_nonempty T hm)]
    apply csSup_le
      (show (homFreeLagrangians (family T)).Nonempty from
        ⟨lagrangian T.toPalette, m, T, template_homFree T, rfl⟩)
    rintro a ⟨n, G, hG, rfl⟩
    exact lagrangian_le_template T G hG
  · exact OrdinaryDensity.lagrangian_le_density_of_homFree
      (family_edges_nonempty T hm) T (template_homFree T)

/-- All hypotheses needed by the finite-family transfer hold for this family. -/
theorem family_spec {m : ℕ} (T : KGraph 3 (Fin m)) (hm : 3 ≤ m) :
    Nonempty (Index T) ∧
      (∀ i, (family T i).edges.Nonempty) ∧
      HomFreeFamily (family T) T ∧
      OrdinaryDensity.density (family T) = lagrangian T.toPalette :=
  ⟨nonemptyIndex T hm, family_edges_nonempty T (by omega), template_homFree T,
    density_family T (by omega)⟩

@[simp] theorem bound_six : bound 6 = 28 := by decide

end SingletonTransfer.Structure.BoundedColorability
