module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Basic.Real.Basic

/-! A finite polynomial equation controls every element of the resulting field. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

open Polynomial IntermediateField

theorem algebraic_degree_bound_in_simple_extension
    (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]
    {s b : ℝ} (p : K[X]) (hp : p ≠ 0) (hroot : aeval s p = 0)
    (hb : b ∈ IntermediateField.adjoin K ({s} : Set ℝ)) :
    IsAlgebraic ℚ b ∧ (minpoly ℚ b).natDegree ≤ Module.finrank ℚ K * p.natDegree := by
  let L := IntermediateField.adjoin K ({s} : Set ℝ)
  have hs : IsAlgebraic K s := ⟨p,hp,hroot⟩
  let : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hs.isIntegral
  let : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
  have hbInt : IsIntegral ℚ (⟨b,hb⟩ : L) := IsIntegral.of_finite ℚ _
  have hbAlg : IsAlgebraic ℚ b :=
    (IntermediateField.coe_isIntegral_iff.mpr hbInt).isAlgebraic
  refine ⟨hbAlg, ?_⟩
  have hmin : minpoly ℚ b = minpoly ℚ (⟨b,hb⟩ : L) :=
    minpoly.algHom_eq (L.val.restrictScalars ℚ) L.val.injective (⟨b,hb⟩ : L)
  calc
    (minpoly ℚ b).natDegree = (minpoly ℚ (⟨b,hb⟩ : L)).natDegree := congrArg natDegree hmin
    _ ≤ Module.finrank ℚ L := minpoly.natDegree_le _
    _ = Module.finrank ℚ K * Module.finrank K L := (Module.finrank_mul_finrank ℚ K L).symm
    _ ≤ Module.finrank ℚ K * p.natDegree := by
      apply Nat.mul_le_mul_left
      rw [show Module.finrank K L = (minpoly K s).natDegree from
        IntermediateField.adjoin.finrank hs.isIntegral]
      exact natDegree_le_of_dvd (minpoly.dvd K s hroot) hp

/-- Adjoining a root of degree at most d to Q(a) multiplies algebraic
degrees by at most d. The conclusion concerns the original real element. -/
theorem algebraic_degree_bound_over_parameter {a s b : ℝ}
    (ha : IsAlgebraic ℚ a) (p : (IntermediateField.adjoin ℚ ({a} : Set ℝ))[X])
    (hp : p ≠ 0) (hroot : aeval s p = 0) {d : ℕ} (hdeg : p.natDegree ≤ d)
    (hb : b ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ ({a} : Set ℝ))
      ({s} : Set ℝ)) :
    IsAlgebraic ℚ b ∧ (minpoly ℚ b).natDegree ≤ d * (minpoly ℚ a).natDegree := by
  let : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({a} : Set ℝ)) :=
    IntermediateField.adjoin.finiteDimensional ha.isIntegral
  obtain ⟨hbAlg,hbdeg⟩ := algebraic_degree_bound_in_simple_extension _ p hp hroot hb
  refine ⟨hbAlg, ?_⟩
  rw [IntermediateField.adjoin.finrank ha.isIntegral] at hbdeg
  exact hbdeg.trans (by simpa [Nat.mul_comm] using
    (Nat.mul_le_mul_left (minpoly ℚ a).natDegree hdeg))

end SingletonTransfer
