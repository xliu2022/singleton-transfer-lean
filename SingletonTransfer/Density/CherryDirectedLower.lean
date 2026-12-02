module

public import SingletonTransfer.Density.CherryWeightedSeeds
public import SingletonTransfer.Density.Directed
public import SingletonTransfer.Palette.RepeatCompletion

/-! Directed face-palette density is bounded by the actual cherry density. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.CherryDensity

open Palette WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]
  [∀ i, DecidableEq (C i)]

theorem directed_face_density_le (F : ∀ i, KGraph 3 (C i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    DirectedDensity.density (FaceFamily.palette F) ≤ density F := by
  apply DirectedDensity.density_le (FaceFamily.palette_tuples_nonempty F hF)
  intro d hd
  by_contra hle
  obtain ⟨c,hc,hseed⟩ := exists_weighted_face_count.{u,v,0} F hF (lt_of_not_ge hle)
  let M := ∑ j : FaceFamily.Index F, (Fintype.card (FaceFamily.Color F j))^2
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 ((M : ℝ)/c))
  obtain ⟨n,hn,P,_,hfree,hP⟩ := hd.2.2 N
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1 : (1 : ℝ) < n := (lt_of_le_of_lt (le_max_left _ _) hN).trans_le hNn
  have hnpos : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith only [hn1])
  obtain ⟨j,hj⟩ := hseed (Fin n) P.repeatCompletion (uniformFinWeight n)
    (isProbabilityWeight_uniformFinWeight hnpos) (hP.repeatCompletion hnpos hd.2.1)
  have hupper := homDensity_repeatCompletion_le_of_free (FaceFamily.palette F j)
    (FaceFamily.palette_rainbow F j) P (hfree j) hnpos
  have hM : (Fintype.card (FaceFamily.Color F j) : ℝ)^2 ≤ M := by
    exact_mod_cast (Finset.single_le_sum (f := fun j : FaceFamily.Index F =>
      (Fintype.card (FaceFamily.Color F j))^2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have htail : (M : ℝ)/(n : ℝ) < c := by
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hnpos)).mpr
    have hlarge : (M : ℝ)/c < n :=
      (lt_of_le_of_lt (le_max_right _ _) hN).trans_le hNn
    have h := (div_lt_iff₀ hc).mp hlarge
    simpa only [mul_comm] using h
  have hh := hupper.trans (div_le_div_of_nonneg_right hM (Nat.cast_nonneg n))
  exact (not_lt_of_ge (hj.trans hh)) htail

end SingletonTransfer.CherryDensity
