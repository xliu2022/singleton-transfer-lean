module

public import SingletonTransfer.Structure.SamplingClassHomFormula
public import SingletonTransfer.Structure.SamplingJoinMassAlignment
public import SingletonTransfer.Structure.ZeroKernelCanonical

/-! # Genuine join representation at the manuscript's fixed optimizing masses -/

@[expose] public section

noncomputable section
set_option maxHeartbeats 1600000
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Set
open scoped unitInterval

universe u v w
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {ι : Type v} {C : ι → Type w}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

attribute [local instance] Classical.propDecidable

/-- Every genuine extremal singleton kernel is represented by the actual
join of its genuine extremal residual restriction, at any proved optimizing
mass pair. Equality holds simultaneously for all homomorphism densities. -/
theorem exists_residual_join_representation
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q)
    (M : OptimalJoinMasses q (n+3) (OrdinaryDensity.density F))
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hH : W.homDensity μ (forbiddenGraph F hF (by omega) q hq) = 0)
    (hext : W.edgeDensity μ =
      OrdinaryDensity.density (fun _ : Unit => forbiddenGraph F hF (by omega) q hq)) :
    ∃ A : Fin q → Set Ω,
      (∀ i, MeasurableSet (A i) ∧ 0 < μ (A i) ∧ μ.real (A i) = M.rootMass) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i) ∧
      μ.real (zeroClassResidual A) = M.dataMass ∧
      ∃ hν : IsProbabilityMeasure μ[|zeroClassResidual A],
        let _ := hν
        let _ := kernelJoinLabelMeasure_probability M.dataMass M.rootMass
          M.data_pos.le M.root_pos.le M.sum_one
        (∀ i, W.homDensity μ[|zeroClassResidual A] (F i) = 0) ∧
        W.edgeDensity μ[|zeroClassResidual A] = OrdinaryDensity.density F ∧
        W.homProfile μ = (W.kernelJoin q).homProfile
          (kernelJoinMeasure μ[|zeroClassResidual A] q M.dataMass M.rootMass) := by
  obtain ⟨center, A, hc, hslope, hA, hdisj, hzero, hRmass, hfree, hdata, hrule, _⟩ :=
    measurable_extremal_classification F hF q hq W μ hH hext
  have hnum := proposition_2_3.{v, w, 0} F hF (by omega) q hq
  have hqpos : 0 < q := by have := hnum.1; omega
  have hthreshold : (n+1)*(n+2) < q := by
    simpa only [show n+3-1 = n+2 by omega, show n+3-2 = n+1 by omega, Nat.mul_comm]
      using hnum.2.1
  have halign := optimalJoinMasses_align_stationary_center hnum.1 hthreshold
    (ordinaryDensity_lt_one F hF) M hc hslope
  have hb : 1-center = M.dataMass := by linarith only [halign.1]
  have hRmass' : μ.real (zeroClassResidual A) = M.dataMass := hRmass.trans hb
  have hR : μ (zeroClassResidual A) ≠ 0 := by
    intro hh
    have hz : μ.real (zeroClassResidual A) = 0 := by simp [measureReal_def, hh]
    rw [hRmass'] at hz
    exact (ne_of_gt M.data_pos) hz
  let hν : IsProbabilityMeasure μ[|zeroClassResidual A] := cond_isProbabilityMeasure hR
  let : IsProbabilityMeasure μ[|zeroClassResidual A] := hν
  let := kernelJoinLabelMeasure_probability M.dataMass M.rootMass
    M.data_pos.le M.root_pos.le M.sum_one
  refine ⟨A, fun i => ⟨(hA i).1, (hA i).2.1, (hA i).2.2.trans halign.2⟩,
    hdisj, hzero, hRmass', hν, hfree, hdata, ?_⟩
  funext G
  apply Subtype.ext
  change W.homDensity μ G.2 = (W.kernelJoin q).homDensity
    (kernelJoinMeasure μ[|zeroClassResidual A] q M.dataMass M.rootMass) G.2
  rw [← hb, ← halign.2]
  exact W.homDensity_eq_kernelJoin_of_cell_rule G.2 μ A (fun i => (hA i).1)
    (fun i => (hA i).2.1) hdisj hqpos hc (fun i => (hA i).2.2) hrule

/-- The root regions recovered above are canonical: every positive
zero square of the prescribed root mass is one of these regions modulo null sets. -/
theorem root_region_eq_zeroClass
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q : ℕ} (A : Fin q → Set Ω)
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    {w : ℝ} (hw : 0 < w) (hmasses : ∀ i, μ.real (A i) = w)
    (B : Set Ω) (hB : MeasurableSet B) (hBmass : μ.real B = w)
    (hBzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, x ∈ B → y ∈ B → W.pairKernel μ x y = 0) :
    ∃ i, B =ᵐ[μ] A i := by
  have hBpos : μ B ≠ 0 := by
    intro hz
    have hr : μ.real B = 0 := by simp [measureReal_def, hz]
    rw [hBmass] at hr
    exact (ne_of_gt hw) hr
  exact ZeroKernel.positive_zero_square_eq_class μ (W.pairKernel μ) A hdisj hzero
    hmasses B hB hBpos hBmass hBzero

end SingletonTransfer.Structure.Hypergraphon
