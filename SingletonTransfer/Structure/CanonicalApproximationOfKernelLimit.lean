module

public import SingletonTransfer.Structure.KernelLimitExtremality
public import SingletonTransfer.Structure.SamplingJoinRepresentation
public import SingletonTransfer.Structure.AnchorRecovery
public import SingletonTransfer.Structure.RecoveredDataDensity

/-!
# Actual canonical approximation along a genuine kernel limit

The output consists of an actual finite partition and its actual hom-free
data core.  All finite loss estimates are proved by sampling; no assumption
about a recovery loss is made.  The supplied kernel convergence is explicit:
this file does not assert the general hypergraph limit representation theorem.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon MeasureTheory ProbabilityTheory Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u v w
variable {r q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
  {Ω : Type w} [MeasurableSpace Ω]

/-- The genuine finite recovery loss vanishes along any near-extremal
sequence whose homomorphism densities converge to an actual kernel. -/
theorem exists_recoveryPartition_of_kernelLimit
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hq : forbiddenThreshold (r + 3) C ≤ q)
    (M : OptimalJoinMasses q (r + 3) (OrdinaryDensity.density F))
    {N : ℕ → ℕ} (G : (j : ℕ) → KGraph (r + 3) (Fin (N j)))
    (hG : NearExtremal (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) N G)
    (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hlim : ∀ A : FiniteGraph (r + 3), Tendsto (fun j => finiteHomDensity A (G j))
      atTop (nhds (W.homDensity μ A.2))) :
    ∃ label : (j : ℕ) → Fin (N j) → Option (Fin q),
      Tendsto (fun j => partitionRecoveryLoss (homImageFamily F (forbiddenOrder C))
        (G j) M.rootMass (label j)) atTop (nhds 0) := by
  have hext := W.kernel_limit_extremal μ
    (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) G hG hlim
  obtain ⟨A, _hA, _hdisj, _hzero, _hmass, hν, hfree, _hdata, hprofile⟩ :=
    exists_residual_join_representation F hF q hq M W μ (hext.1 ()) hext.2
  let ν := μ[|zeroClassResidual A]
  let : IsProbabilityMeasure ν := hν
  let := kernelJoinLabelMeasure_probability M.dataMass M.rootMass
    M.data_pos.le M.root_pos.le M.sum_one
  have hQ (i : HomImageIndex F (forbiddenOrder C)) :
      W.homDensity ν (homImageFamily F (forbiddenOrder C) i) = 0 := by
    obtain ⟨a, ⟨f⟩⟩ := i.property
    exact W.homDensity_zero_of_graphHom f ν (hfree a)
  have hjoin : ∀ B : FiniteGraph (r + 3),
      Tendsto (fun j => finiteHomDensity B (G j)) atTop
        (nhds ((W.kernelJoin q).homDensity
          (kernelJoinMeasure ν q M.dataMass M.rootMass) B.2)) := by
    intro B
    have he := congrArg Subtype.val (congrFun hprofile B)
    change W.homDensity μ B.2 = (W.kernelJoin q).homDensity
      (kernelJoinMeasure ν q M.dataMass M.rootMass) B.2 at he
    rw [← he]
    exact hlim B
  exact AnchorWitnessSampling.exists_anchorPartition_vanishingLoss W ν
    M.dataMass M.rootMass M.data_pos.le M.root_pos M.sum_one
    (proposition_2_3.{u, v, 0} F hF (by omega) q hq).1
    (homImageFamily F (forbiddenOrder C)) hQ N G hG.1 hjoin

/-- Proposition 4.2 along a supplied genuine kernel limit, with the actual
finite core, actual H-free join, and all asserted asymptotic quantities. -/
theorem canonicalApproximation_of_kernelLimit
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hq : forbiddenThreshold (r + 3) C ≤ q)
    (M : OptimalJoinMasses q (r + 3) (OrdinaryDensity.density F))
    {N : ℕ → ℕ} (G : (j : ℕ) → KGraph (r + 3) (Fin (N j)))
    (hG : NearExtremal (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) N G)
    (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hlim : ∀ A : FiniteGraph (r + 3), Tendsto (fun j => finiteHomDensity A (G j))
      atTop (nhds (W.homDensity μ A.2))) :
    ∃ label : (j : ℕ) → Fin (N j) → Option (Fin q),
      (∀ i : Fin q, Tendsto (fun j => ((labelFiber (label j) (some i)).card : ℝ) / N j)
        atTop (nhds M.rootMass)) ∧
      Tendsto (fun j => ((labelFiber (label j) none).card : ℝ) / N j)
        atTop (nhds M.dataMass) ∧
      Tendsto (fun j => (labelFiber (label j) none).card) atTop atTop ∧
      (∀ j, (recoveredData F hF (G j) (label j)).edges ⊆
        ((G j).induce (labelFiber (label j) none)).edges ∧
        HomFreeFamily F (recoveredData F hF (G j) (label j))) ∧
      Tendsto (fun j => (recoveredData F hF (G j) (label j)).uniformValue)
        atTop (nhds (OrdinaryDensity.density F)) ∧
      (∀ j, ¬ Nonempty (Hom (forbiddenGraph F hF (by omega) q hq)
        (recoveredJoin F hF (G j) (label j)))) ∧
      Tendsto (fun j => labeledEditDistance (G j) (recoveredJoin F hF (G j) (label j)))
        atTop (nhds 0) := by
  obtain ⟨label, hL⟩ := exists_recoveryPartition_of_kernelLimit F hF hq M G hG W μ hlim
  have hb : 1 - (q : ℝ) * M.rootMass = M.dataMass := by linarith only [M.sum_one]
  have hd : Tendsto (fun j => ((labelFiber (label j) none).card : ℝ) / N j)
      atTop (nhds M.dataMass) := by
    simpa only [hb] using tendsto_dataFraction_of_recoveryLoss
      (homImageFamily F (forbiddenOrder C)) G M.rootMass label hG.1 hL
  refine ⟨label,
    tendsto_rootFraction_of_recoveryLoss (homImageFamily F (forbiddenOrder C))
      G M.rootMass label hL, hd, ?_,
    fun j => recoveredData_spec F hF (G j) (label j), ?_,
    fun j => recoveredJoin_homFree F hF (by omega) hq (G j) (label j), ?_⟩
  · exact tendsto_card_atTop_of_positive_fraction
      (fun j => (labelFiber (label j) none).card) hG.1 M.data_pos hd
  · exact recoveredData_extremal_density F (by omega) hF hq M
      order_le_forbiddenOrder G hG label hL
  · exact tendsto_labeledEditDistance_recoveredJoin F (by omega) hF
      order_le_forbiddenOrder G M.rootMass label hG.1 (by rw [hb]; exact M.data_pos) hL

end SingletonTransfer.Structure
