module

public import Mathlib.Probability.Independence.Basic

/-!
# Independence of full arrays from their finite restrictions

Independence of every pair of finite restrictions implies independence of
two full product-valued random variables.  This is a sigma-algebra argument
and does not assume independent coordinates inside either array.
-/

@[expose] public section

namespace SingletonTransfer.Structure

open MeasureTheory ProbabilityTheory

variable {Ω ι κ : Type*} {A : ι → Type*} {B : κ → Type*}
  [MeasurableSpace Ω] [∀ i, MeasurableSpace (A i)] [∀ j, MeasurableSpace (B j)]

omit [MeasurableSpace Ω] in
/-- Finite coordinate restrictions generate the full array sigma-algebra. -/
theorem comap_pi_eq_iSup_finset (X : Ω → ∀ i, A i) :
    MeasurableSpace.comap X MeasurableSpace.pi =
      ⨆ J : Finset ι,
        MeasurableSpace.comap (fun ω => J.restrict (X ω)) MeasurableSpace.pi := by
  classical
  simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  apply le_antisymm
  · apply iSup_le
    intro i
    exact le_iSup_of_le {i} (le_iSup_of_le ⟨i, Finset.mem_singleton_self i⟩ le_rfl)
  · apply iSup_le
    intro J
    apply iSup_le
    intro i
    exact le_iSup_of_le i.val le_rfl

omit [MeasurableSpace Ω] in
theorem monotone_comap_pi_finset (X : Ω → ∀ i, A i) :
    Monotone (fun J : Finset ι =>
      MeasurableSpace.comap (fun ω => J.restrict (X ω)) MeasurableSpace.pi) := by
  intro I J hIJ
  simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  apply iSup_le
  intro i
  exact le_iSup_of_le ⟨i.val, hIJ i.property⟩ le_rfl

/-- A genuine lifting theorem for independence: finite blocks can be
dependent internally, but each left block is independent of each right block. -/
theorem indepFun_pi_of_finite_restrictions
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → ∀ i, A i) (Y : Ω → ∀ j, B j)
    (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ (I : Finset ι) (J : Finset κ),
      IndepFun (fun ω => I.restrict (X ω)) (fun ω => J.restrict (Y ω)) μ) :
    IndepFun X Y μ := by
  classical
  have hx (I : Finset ι) :
      Measurable (fun ω => I.restrict (X ω)) :=
    .of_eval fun _ => (measurable_pi_apply _).comp hX
  have hy (J : Finset κ) :
      Measurable (fun ω => J.restrict (Y ω)) :=
    .of_eval fun _ => (measurable_pi_apply _).comp hY
  rw [IndepFun_iff_Indep, comap_pi_eq_iSup_finset X]
  apply indep_iSup_of_monotone
  · intro I
    apply Indep.symm
    rw [comap_pi_eq_iSup_finset Y]
    apply indep_iSup_of_monotone
    · intro J
      exact ((IndepFun_iff_Indep _ _ _).mp (h I J)).symm
    · exact fun J => (hy J).comap_le
    · exact (hx I).comap_le
    · exact monotone_comap_pi_finset Y
  · exact fun I => (hx I).comap_le
  · exact hY.comap_le
  · exact monotone_comap_pi_finset X

end SingletonTransfer.Structure
