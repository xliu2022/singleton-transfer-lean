module

public import SingletonTransfer.Structure.TemplateAtomicRestriction
public import SingletonTransfer.Structure.TemplateApproach
public import SingletonTransfer.Structure.SamplingJoinRepresentation

/-!
# Every approached target template is a join of a finite data template

The template is represented on its own finite atomic class space. The
measurable classification applies without an atomlessness assumption, and
its actual residual probability law has finite positive support. Removing
zero-mass colors therefore produces a finite data template, preserving every
homomorphism density. No general representation theorem for limits is used.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon MeasureTheory ProbabilityTheory
attribute [local instance] Classical.propDecidable

universe u v
variable {n q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The template-classification assertion in Proposition 5.2, with actual
approaching finite graphs and equality of all limiting homomorphism densities. -/
theorem ApproachedTemplate.exists_join_dataTemplate
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hq : forbiddenThreshold (n+3) C ≤ q)
    (M : OptimalJoinMasses q (n+3) (OrdinaryDensity.density F))
    {P : FiniteWeightedTemplate (n+3)}
    (hP : ApproachedTemplate
      (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) P) :
    ∃ T : FiniteWeightedTemplate (n+3),
      (∀ i, T.kernel.homDensity T.measure (F i) = 0) ∧
      T.kernel.edgeDensity T.measure = OrdinaryDensity.density F ∧
      P.profile = (T.join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one).profile := by
  obtain ⟨hH, hext⟩ := hP.kernel_extremal
  obtain ⟨A, _, _, _, _, hν, hfree, hdata, hprofile⟩ :=
    exists_residual_join_representation F hF q hq M P.kernel P.measure (hH ()) hext
  let ν := P.measure[|zeroClassResidual A]
  let : IsProbabilityMeasure ν := hν
  let := kernelJoinLabelMeasure_probability M.dataMass M.rootMass
    M.data_pos.le M.root_pos.le M.sum_one
  let T := P.atomicRestriction ν
  refine ⟨T, fun i => (P.atomicRestriction_kernel_homDensity ν (F i)).trans (hfree i), ?_, ?_⟩
  · exact (T.kernel.homDensity_edgeGraph T.measure).symm.trans
      ((P.atomicRestriction_kernel_homDensity ν (edgeGraph (n+3))).trans
        ((P.kernel.homDensity_edgeGraph ν).trans hdata))
  · have hPprofile : P.kernel.homProfile P.measure = P.profile := by
      funext Q
      exact Subtype.ext (P.kernel_homDensity_profile Q)
    have hTprofile : T.profile = P.kernel.homProfile ν := P.atomicRestriction_profile ν
    calc
      P.profile = P.kernel.homProfile P.measure := hPprofile.symm
      _ = (P.kernel.kernelJoin q).homProfile
          (kernelJoinMeasure ν q M.dataMass M.rootMass) := hprofile
      _ = joinProfile q M.dataMass M.rootMass M.data_pos.le M.root_pos.le M.sum_one T.profile := by
        rw [P.kernel.homProfile_kernelJoin ν M.dataMass M.rootMass
          M.data_pos.le M.root_pos.le M.sum_one, hTprofile]
      _ = (T.join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one).profile :=
        (T.profile_join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one).symm

end SingletonTransfer.Structure
