module

public import SingletonTransfer.Structure.ForbiddenProduct
public import SingletonTransfer.Transforms.PhiMaximizer
public import SingletonTransfer.Palette.ForbiddenGap

/-! Actual positive optimal masses for the manuscript's join. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open KGraph Palette

universe u v
variable {k q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem ordinaryDensity_lt_one (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) : OrdinaryDensity.density F < 1 := by
  rw [OrdinaryDensity.density_eq_ordinaryDeficientCapacity F hF]
  exact ordinaryDeficientCapacity_lt_one (fun i => (F i).toPalette)
    (fun i => toPalette_tuples_nonempty (hF i)) (Classical.arbitrary ι)
    ((F (Classical.arbitrary ι)).toPalette_rainbow)

/-- Positive root/data masses together with their proved optimizing property. -/
structure OptimalJoinMasses (q k : ℕ) (a : ℝ) where
  rootMass : ℝ
  dataMass : ℝ
  root_pos : 0 < rootMass
  data_pos : 0 < dataMass
  sum_one : dataMass + q * rootMass = 1
  maximizes : phiObjective q k a (1 - dataMass) = phi q k a

theorem exists_optimalJoinMasses (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q) :
    Nonempty (OptimalJoinMasses q k (OrdinaryDensity.density F)) := by
  have hprop := proposition_2_3.{u, v, 0} F hF hk q hq
  have hqpos : 0 < q := by have := hprop.1; omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hcurv := hprop.2.1
  have he1 : m + 2 - 1 = m + 1 := by omega
  have he2 : m + 2 - 2 = m := by omega
  rw [he1, he2, Nat.mul_comm] at hcurv
  obtain ⟨s, hs, hvalue, _, _⟩ := exists_phi_maximizer_interior q m hprop.1 hcurv
    (ordinaryDensity_lt_one F hF)
  refine ⟨⟨s / q, 1 - s, div_pos hs.1 (Nat.cast_pos.mpr hqpos), sub_pos.mpr hs.2,
    ?_, ?_⟩⟩
  · have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hqpos)
    field_simp
    ring
  · simpa only [sub_sub_cancel] using hvalue.symm

def optimalJoinMasses (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q) :
    OptimalJoinMasses q k (OrdinaryDensity.density F) :=
  Classical.choice (exists_optimalJoinMasses F hF hk q hq)

end SingletonTransfer.Structure
