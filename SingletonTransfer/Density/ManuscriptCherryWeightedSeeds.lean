module

public import SingletonTransfer.Density.CherryCountingCriterion
public import SingletonTransfer.Palette.ManuscriptIncidenceCounts

/-! The weighted seed sum in the manuscript's literal `(ij,ik,jk)`
coordinates, on actual edge-shadow colours and all original vertex orders. -/

@[expose] public section

namespace SingletonTransfer.Palette

universe u

theorem permutePositions_reverse_reverse {k : ℕ} {V : Type u} [DecidableEq V]
    (P : Palette k V) :
    (P.permutePositions Fin.revPerm).permutePositions Fin.revPerm = P := by
  cases P
  simp [permutePositions, Finset.image_image, Function.comp_def]

end SingletonTransfer.Palette

namespace SingletonTransfer.CherryDensity

open Palette
open scoped BigOperators

universe u v w

variable {ι : Type u} [Fintype ι] {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Lemma 6.6 with its literal manuscript shadow palettes. The original
positive seed constant and the host probability weights are unchanged. -/
theorem exists_weighted_manuscript_shadow_sum (F : ∀ i, KGraph 3 (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd : density F < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type w) [Fintype V] (P : Palette 3 V) (μ : V → ℝ),
      IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ d →
        c ≤ ∑ j : FaceFamily.Index F,
          ((F j.1).relabel j.2).manuscriptShadowPalette.homDensity P μ := by
  classical
  obtain ⟨c, hc, hcount⟩ := exists_weighted_face_sum F hF hd
  refine ⟨c, hc, ?_⟩
  intro V inst P μ hμ hP
  have hsum := hcount V (P.permutePositions Fin.revPerm) μ hμ
    (hP.permutePositions Fin.revPerm)
  refine hsum.trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  have hj := KGraph.manuscriptShadow_homDensity_reverse
    ((F j.1).relabel j.2) (P.permutePositions Fin.revPerm) hμ
  simpa only [permutePositions_reverse_reverse, FaceFamily.palette] using hj.symm

end SingletonTransfer.CherryDensity
