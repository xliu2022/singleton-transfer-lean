module

public import SingletonTransfer.Density.CherryUpper
public import SingletonTransfer.Density.DirectedHomomorphism
public import SingletonTransfer.Density.DirectedJoinLower
public import SingletonTransfer.Hypergraph.PairRootTransport
public import SingletonTransfer.Hypergraph.PairRootObstruction

/-! The full pair-label compiler has matching original-host cherry density bounds. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.CherryDensity

universe u v w z
variable {ι : Type u} [Fintype ι] {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
  {W : Type w} [Fintype W] [DecidableEq W]

theorem psi_le_density_of_fullPairRootDichotomy
    (F : ∀ i, KGraph 3 (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (H : KGraph 3 W) (hH : H.edges.Nonempty) (q : ℕ)
    (hlabels : KGraph.fullPairRootDichotomy F H q) :
    psi q (density F) ≤ density (fun _ : Unit => H) := by
  rw [density_eq_directed_face_density F hF,
    density_eq_directed_face_density (fun _ : Unit => H) (fun _ => hH)]
  apply DirectedDensity.psi_le_density_of_outside (Palette.FaceFamily.palette F)
    (Palette.FaceFamily.palette (fun _ : Unit => H))
    (Palette.FaceFamily.palette_tuples_nonempty F hF)
    (Palette.FaceFamily.palette_tuples_nonempty _ (fun _ => hH)) q
  intro j
  exact (hlabels.relabel j.2).not_joinPartition F (H.relabel j.2)

end SingletonTransfer.CherryDensity

namespace SingletonTransfer.CherryDensity

universe u v
variable {W : Type u} [Fintype W] [LinearOrder W] {V : Type v} [Fintype V]

theorem density_le_of_faceColouring (H : KGraph 3 W) (hH : H.edges.Nonempty)
    (P : Palette 3 V) (hP : P.tuples.Nonempty) (hR : P.Rainbow)
    (f : KGraph.FaceColouring H P) :
    density (fun _ : Unit => H) ≤ DirectedDensity.density (fun _ : Unit => P) := by
  classical
  rw [density_eq_directed_face_density (fun _ : Unit => H) (fun _ => hH)]
  apply DirectedDensity.density_le_of_homs (fun _ : Unit => P)
    (Palette.FaceFamily.palette (fun _ : Unit => H)) (fun _ => hP) (fun _ => hR)
    (Palette.FaceFamily.palette_tuples_nonempty _ (fun _ => hH))
  intro _
  exact Palette.FaceFamily.exists_index_of_colouring (fun _ : Unit => H) () f

end SingletonTransfer.CherryDensity
