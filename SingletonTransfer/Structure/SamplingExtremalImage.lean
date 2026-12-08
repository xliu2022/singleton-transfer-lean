module

public import SingletonTransfer.Structure.SamplingJoinRepresentation
public import SingletonTransfer.Structure.SamplingProfileRealization

/-! # A genuine extremal singleton kernel has a joined extremal data profile -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Set

universe u v
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {ι : Type v} [Fintype ι] [Nonempty ι]

/-- The residual kernel is first proved genuinely free and extremal, then
its actual finite-sample realization places its profile in the finite extremal
profile space. The original profile is its actual join image. -/
theorem extremal_kernel_profile_mem_join_image
    (F : ι → FiniteGraph (n+3)) (hF : ∀ i, (F i).2.edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) (fun i => Fin (F i).1) ≤ q)
    (M : OptimalJoinMasses q (n+3) (OrdinaryDensity.density (fun i => (F i).2)))
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hH : W.homDensity μ (forbiddenGraph (fun i => (F i).2) hF (by omega) q hq) = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density
      (fun _ : Unit => forbiddenGraph (fun i => (F i).2) hF (by omega) q hq)) :
    W.homProfile μ ∈ (joinProfile q M.dataMass M.rootMass M.data_pos.le M.root_pos.le M.sum_one) ''
      extremalProfiles F := by
  obtain ⟨A, _, _, _, _, hν, hfree, hdata, hprofile⟩ :=
    exists_residual_join_representation (fun i => (F i).2) hF q hq M W μ hH hext
  let : IsProbabilityMeasure μ[|zeroClassResidual A] := hν
  let := kernelJoinLabelMeasure_probability M.dataMass M.rootMass
    M.data_pos.le M.root_pos.le M.sum_one
  refine ⟨W.homProfile μ[|zeroClassResidual A],
    W.homProfile_mem_extremalProfiles (by omega) F _ hfree hdata, ?_⟩
  exact (W.homProfile_kernelJoin μ[|zeroClassResidual A] M.dataMass M.rootMass
    M.data_pos.le M.root_pos.le M.sum_one).symm.trans hprofile.symm

end SingletonTransfer.Structure.Hypergraphon
