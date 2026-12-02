module

public import SingletonTransfer.Palette.RootRepairBlockLabels
public import SingletonTransfer.Palette.ShadowAvoidanceDegree

/-!
# Tests for every original color outside the repaired core

A high-degree color can avoid at most one surviving root block. If it
avoids one, the actual missing data-square probability is small enough
for the previously constructed bounded root-pinning theorem.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w
variable {q : ℕ} {V : Type u} [Fintype V] {ι : Type v} {W : ι → Type w}
variable {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V} {μ : V → ℝ} {a κ ζ e : ℝ}

attribute [local instance] Classical.propDecidable

namespace RootRepairCore

variable (C : RootRepairCore A q Q μ a κ ζ e)

def AvoidsRoot (x : V) (i : Fin q) : Prop := ∀ y ∈ C.rootColors i, ¬ Q.Cooccurs x y

theorem avoidsRoot_unique (hμ : IsProbabilityWeight μ) (hpos : ∀ x, 0 < μ x)
    (hdeg : Q.CoordinateDegreeAtLeast μ (phi q 3 a)) (x : V)
    {i j : Fin q} (hi : C.AvoidsRoot x i) (hj : C.AvoidsRoot x j) : i = j := by
  by_contra hij
  have havoid : ∀ y ∈ C.rootColors i ∪ C.rootColors j, ¬ Q.Cooccurs x y := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hi y hy
    · exact hj y hy
  have hupper := conditionalDegree_le_square_compl_mass Q hμ 0 x _ havoid
  have hmass : mass μ (C.rootColors i ∪ C.rootColors j) =
      mass μ (C.rootColors i) + mass μ (C.rootColors j) :=
    Finset.sum_union (C.rootColors_disjoint hij)
  rw [hmass, C.rootColors_mass, C.rootColors_mass] at hupper
  have hnum := C.numeric.2.2.2.2.2.2.1 i j
  rw [← C.retained_mass_eq hμ, mul_add] at hnum
  have hlow := hdeg 0 x (hpos x)
  linarith only [hupper, hnum, hlow]

theorem missing_data_le_of_avoidsRoot (hμ : IsProbabilityWeight μ) (hpos : ∀ x, 0 < μ x)
    (hdeg : Q.CoordinateDegreeAtLeast μ (phi q 3 a))
    (hind : ∀ i, ∀ x ∈ C.rootColors i, ∀ y ∈ C.rootColors i, ¬ Q.Cooccurs x y)
    (x : V) (i : Fin q) (havoid : C.AvoidsRoot x i) (s : Fin 3) :
    mean (piWeight (fun _ : Fin 2 => C.dataWeight))
      (fun z => if Fin.insertNth s x ![C.dataInto (z 0), C.dataInto (z 1)] ∉ Q.tuples
        then (1 : ℝ) else 0) ≤ ζ := by
  let T := fixedLinkTemplate s x (rootAvailablePairs Q C.labelsOn s i)
  have hsub : Q.tuples ⊆ T.tuples := subset_fixedLinkTemplate Q s x _
    (link_subset_rootAvailablePairs Q C.labelsOn (C.noRepeatedLabelsOn_of_independent hind) s x i
      (fun y hy => havoid y ((C.labelsOn_eq_some_iff y i).mp hy)))
  have hallowed (y : V) (hy : y ∈ C.dataColors) (z : V) (hz : z ∈ C.dataColors) :
      Fin.insertNth s x ![y, z] ∈ T.tuples := by
    apply (insertNth_mem_fixedLinkTemplate s x _ ![y, z]).mpr
    exact data_pair_mem_rootAvailablePairs Q C.labelsOn s i (C.labelsOn_data y hy) (C.labelsOn_data z hz)
  have hrect := rectangle_missing_mass_le Q T hsub hμ.1 C.dataColors C.dataColors s x hallowed
  have htemplate : conditionalDegree T μ s x = rootLinkAvailable (rootBlockMass μ C.labelsOn) i := by
    rw [conditionalDegree_fixedLinkTemplate, mass_rootAvailablePairs Q C.labelsOn hμ]
  have hnum : rootLinkAvailable (rootBlockMass μ C.labelsOn) i - phi q 3 a <
      ζ * mass μ C.dataColors ^ 2 := by
    have h := C.numeric.2.2.2.2.2.2.2 i
    rw [← C.retained_mass_eq hμ, ← C.dataColors_mass hμ] at h
    simp_rw [← C.rootColors_mass] at h
    rw [show rootBlockMass μ C.labelsOn = (fun j => mass μ (C.rootColors j)) from
      funext C.rootBlockMass_labelsOn]
    exact h
  have hlow := hdeg s x (hpos x)
  rw [htemplate] at hrect
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos (C.dataColors_pos hμ))).mp
  rw [C.data_pair_mean_mul_mass_sq hμ
    (fun y z => if Fin.insertNth s x ![y, z] ∉ Q.tuples then (1 : ℝ) else 0)]
  simp only [mul_ite, mul_one, mul_zero]
  linarith only [hrect, hnum, hlow]

end RootRepairCore
end SingletonTransfer.Palette
