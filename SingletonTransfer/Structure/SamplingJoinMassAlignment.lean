module

public import SingletonTransfer.Structure.OptimalMasses

/-! # The zero-class masses equal any proved optimizing join masses -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open Set

/-- The interior stationary root mass agrees with the already constructed
optimal join masses; this removes any dependence on the optimizer chosen
inside the measurable classification. -/
theorem optimalJoinMasses_align_stationary_center {q n : ℕ} {α center : ℝ}
    (hq : n+3 ≤ q) (hthreshold : (n+1)*(n+2) < q) (hα : α < 1)
    (M : OptimalJoinMasses q (n+3) α) (hc : center ∈ Ioo (0 : ℝ) 1)
    (hzero : phiObjectiveSlope q (n+3) α center = 0) :
    center = 1-M.dataMass ∧ center/q = M.rootMass := by
  have hqpos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : 1-M.dataMass ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have hp := mul_pos hqpos M.root_pos
      linarith only [M.sum_one, hp]
    · linarith only [M.data_pos]
  obtain ⟨s, _, _, _, huniq⟩ := exists_phi_maximizer_interior q (n+1) hq hthreshold hα
  have hcur := phi_eq_at_stationarity q (n+1) hq hthreshold hα.le ⟨hc.1.le, hc.2.le⟩ hzero
  have hcenter : center = 1-M.dataMass :=
    (huniq center ⟨hc.1.le, hc.2.le⟩ hcur.symm).trans (huniq _ hm M.maximizes).symm
  refine ⟨hcenter, (div_eq_iff (ne_of_gt hqpos)).mpr ?_⟩
  rw [mul_comm]
  linarith only [hcenter, M.sum_one]

end SingletonTransfer.Structure
