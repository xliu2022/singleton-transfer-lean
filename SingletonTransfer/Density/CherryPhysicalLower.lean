module

public import SingletonTransfer.Density.PairRootLowerModels
public import SingletonTransfer.Density.DirectedPsiLowerModels
public import SingletonTransfer.Density.CherryUpper

/-! The original physical pair-label lower bound, including every non-edge face and source isolate. -/

@[expose] public section

namespace SingletonTransfer.CherryDensity

universe u v w
variable {ι : Type u} [Fintype ι] {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
  {W : Type w} [Fintype W] [DecidableEq W]

theorem psi_le_density_of_pairRootDichotomy
    (F : ∀ i, KGraph 3 (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (H : KGraph 3 W) (hH : H.edges.Nonempty) (q : ℕ)
    (hlabels : KGraph.pairRootDichotomy F H q) :
    psi q (density F) ≤ density (fun _ : Unit => H) := by
  rw [density_eq_directed_face_density F hF,
    density_eq_directed_face_density (fun _ : Unit => H) (fun _ => hH)]
  exact DirectedDensity.psi_le_density_of_lower_models (Palette.FaceFamily.palette F)
    (Palette.FaceFamily.palette (fun _ : Unit => H))
    (Palette.FaceFamily.palette_tuples_nonempty F hF)
    (Palette.FaceFamily.palette_tuples_nonempty _ (fun _ => hH)) q
    (fun _ ha _ hb => DirectedDensity.realizable_below_psi_of_pairRootDichotomy F H q hlabels ha hb)

end SingletonTransfer.CherryDensity
