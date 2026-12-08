module

public import SingletonTransfer.Structure.ArrayCoordinateInformation
public import SingletonTransfer.Structure.ConditionalExpectationTransport

/-!
# Conditional expectation from finite coordinate transport

The finite-coordinate density theorem and the actual measure-preserving
transport theorem are combined here.  The transformation hypothesis is
finite and explicit: for each finite set of coordinates it must fix the
observed variable and send those coordinates into the smaller information
space.  Array permutation constructions discharge this hypothesis separately.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open MeasureTheory ArrayCoordinateInformation

variable {Ω ι : Type*} {C : ι → Type*}
  [m₀ : MeasurableSpace Ω] [∀ i, MeasurableSpace (C i)]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Finite actual changes of variables suffice for equality of coordinate
conditional expectations. -/
theorem condExpL2_coordinate_eq_of_finite_transport
    (X : Ω → ∀ i, C i) (hX : Measurable X) (I J : Set ι) (hIJ : I ⊆ J)
    (f : Lp ℝ 2 μ)
    (htransport : ∀ K : Finset J, ∃ T : Ω → Ω,
      MeasurePreserving T μ μ ∧ (fun ω => f (T ω)) =ᵐ[μ] f ∧
      MeasurableSpace.comap T (finiteSigma X J K) ≤ sigma X I) :
    (condExpL2 ℝ ℝ (sigma_le X hX J) f : Lp ℝ 2 μ) =
      (condExpL2 ℝ ℝ (sigma_le X hX I) f : Lp ℝ 2 μ) := by
  classical
  let U : Finset J → Submodule ℝ (Lp ℝ 2 μ) :=
    fun K => lpMeas ℝ ℝ (finiteSigma X J K) 2 μ
  have hU : Directed (· ≤ ·) U := by
    intro K L
    refine ⟨K ∪ L, ?_, ?_⟩
    · exact lpMeas_mono_of_le (finiteSigma_mono X J Finset.subset_union_left)
    · exact lpMeas_mono_of_le (finiteSigma_mono X J Finset.subset_union_right)
  apply condExpL2_eq_of_dense_measurePreserving_tests
    (sigma_mono X hIJ) (sigma_le X hX J) f ((⨆ K, U K : Submodule ℝ (Lp ℝ 2 μ)) : Set _)
  · rw [← Submodule.topologicalClosure_coe, ← lpMeas_sigma_eq_closure X hX J]
  · intro g hg
    obtain ⟨K, hK⟩ := (Submodule.mem_iSup_of_directed U hU).mp hg
    obtain ⟨T, hT, hfix, hcomap⟩ := htransport K
    refine ⟨T, hT, hfix, ?_⟩
    have hgmeas : AEStronglyMeasurable[finiteSigma X J K] g μ := hK
    refine ⟨hgmeas.mk g ∘ T, ?_, ?_⟩
    · exact hgmeas.stronglyMeasurable_mk.comp_measurable
        (measurable_iff_comap_le.mpr hcomap)
    · exact hT.quasiMeasurePreserving.ae_eq_comp hgmeas.ae_eq_mk

/-- The same finite transport criterion for ordinary conditional expectations. -/
theorem condExp_coordinate_eq_of_finite_transport
    (X : Ω → ∀ i, C i) (hX : Measurable X) (I J : Set ι) (hIJ : I ⊆ J)
    {f : Ω → ℝ} (hf : MemLp f 2 μ)
    (htransport : ∀ K : Finset J, ∃ T : Ω → Ω,
      MeasurePreserving T μ μ ∧ (fun ω => f (T ω)) =ᵐ[μ] f ∧
      MeasurableSpace.comap T (finiteSigma X J K) ≤ sigma X I) :
    μ[f | sigma X J] =ᵐ[μ] μ[f | sigma X I] := by
  apply condExp_ae_eq_of_condExpL2_eq (sigma_mono X hIJ) (sigma_le X hX J) hf
  apply condExpL2_coordinate_eq_of_finite_transport X hX I J hIJ
  intro K
  obtain ⟨T, hT, hfix, hcomap⟩ := htransport K
  refine ⟨T, hT, ?_, hcomap⟩
  exact (hT.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp).trans
    (hfix.trans hf.coeFn_toLp.symm)

end SingletonTransfer.Structure
