module

public import SingletonTransfer.Palette.ManuscriptIncidenceFamily
public import SingletonTransfer.Palette.HomDensitySupport

/-! Exact weighted homomorphism counts on the original manuscript shadow
relation, including its literal (ij,ik,jk) position convention. -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u

theorem manuscriptShadow_homDensity_reverse {n : ℕ} (F : KGraph 3 (Fin n))
    {C : Type u} [Fintype C] [DecidableEq C] (P : Palette 3 C) {μ : C → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) :
    F.manuscriptShadowPalette.homDensity (P.permutePositions Fin.revPerm) μ =
      F.facePalette.homDensity P μ := by
  classical
  change F.manuscriptFacePalette.finiteSupportPalette.homDensity
    (P.permutePositions Fin.revPerm) μ = _
  rw [Palette.homDensity_finiteSupport _ _ hμ,manuscriptFacePalette_eq,
    Palette.homDensity_permutePositions]

end SingletonTransfer.KGraph
