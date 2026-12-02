module

public import SingletonTransfer.Density.CherryWeightedSeeds

/-! Every genuinely deficient weighted palette gives a lower bound for
the original cherry density. -/

@[expose] public section

namespace SingletonTransfer.CherryDensity

universe u v w

theorem le_density_of_weighted_palette
    {ι : Type u} [Fintype ι] {V : ι → Type v} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (F : ∀ i, KGraph 3 (V i))
    (hF : ∀ i, (F i).edges.Nonempty) {C : Type w} [Fintype C]
    (P : Palette 3 C) (μ : C → ℝ) (hμ : Palette.IsProbabilityWeight μ)
    {d : ℝ} (hd : P.CompletionDegreeAtLeast μ d)
    (hfree : Palette.Deficient (Palette.FaceFamily.palette F) P) :
    d ≤ density F := by
  classical
  by_contra h
  obtain ⟨c,hc,hcount⟩ := exists_weighted_face_count F hF (lt_of_not_ge h)
  obtain ⟨j,hj⟩ := hcount C P μ hμ hd
  have hempty : Palette.homFunctions (Palette.FaceFamily.palette F j) P = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    exact hfree j ⟨⟨f,Palette.mem_homFunctions.mp hf⟩⟩
  have hz : Palette.homDensity (Palette.FaceFamily.palette F j) P μ = 0 := by
    rw [Palette.homDensity,hempty]
    exact Finset.sum_empty
  exact (not_le_of_gt hc) (hj.trans_eq hz)

end SingletonTransfer.CherryDensity
