module

public import SingletonTransfer.Structure.TemplateStabilityForwardKernel
public import SingletonTransfer.Structure.TemplateStabilityNumberReverse
public import SingletonTransfer.Structure.ApproximationCompactness
public import SingletonTransfer.Structure.KernelProfileClosure

/-!
# Conditional completion of the fixed-template stability correspondence

This module retains a conditional assembly from the genuine representation
premise `hrep : limitProfiles k ⊆ kernelProfiles k`. The premise is now
proved in `ProfileKernelRepresentation`; `FixedTemplateTransfer` gives the
unconditional public equivalence and equality of minimum template numbers.
The statements here remain independent implications and declare no axiom.

The compactness reduction, kernel-limit finite recovery, actual template
edit estimates, and reverse direction are all proved elsewhere. This
module connects them. No partition, recovery conclusion, or desired
approximation is supplied as an extra premise.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon MeasureTheory Filter
open scoped Topology

attribute [local instance] Classical.propDecidable

universe u v
variable {k q t : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Conditional forward stability. The representation property is
explicit; all sequence extraction and actual finite edit conclusions are
derived from it and from the previously proved kernel-limit theorem. -/
theorem StableRelativeTo.join_of_profileRepresentation
    (hrep : limitProfiles k ⊆ kernelProfiles k)
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density F))
    {T : Fin t → FiniteWeightedTemplate k} (hT : StableRelativeTo F T) :
    StableRelativeTo (fun _ : Unit => forbiddenGraph F hF hk q hq)
      (fun i => (T i).join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one) := by
  have hhom : HomConvergentApproximation
      (fun _ : Unit => forbiddenGraph F hF hk q hq)
      (fun ε n G => comparisonDistance
        (fun i => ((T i).join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one).realization n)
        G < ε) := by
    intro N G hG p hp hlim ε hε
    obtain ⟨Ω, m, μ, hμ, W, rfl⟩ := hrep hp
    let : MeasurableSpace Ω := m
    let : IsProbabilityMeasure μ := hμ
    have hlimW : ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (G j))
        atTop (𝓝 (W.homDensity μ A.2)) := hlim
    exact (hT.join_approximates_of_kernelLimit F hF hk q hq M G hG W μ hlimW).eventually
      (gt_mem_nhds hε)
  have hseq := sequentialApproximation_of_homConvergent hhom
  refine ⟨hT.1, fun N G hG => tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    exact Filter.Eventually.of_forall fun j =>
      ha.trans_le (comparisonDistance_nonneg _ (G j))
  · intro ε hε
    exact hseq N G hG ε hε

/-- Conditional prescribed-list equivalence. The reverse implication is
unconditional; only the forward implication uses `hrep`. -/
theorem stableRelativeTo_join_iff_of_profileRepresentation
    (hrep : limitProfiles k ⊆ kernelProfiles k)
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density F))
    (T : Fin t → FiniteWeightedTemplate k) :
    StableRelativeTo F T ↔
      StableRelativeTo (fun _ : Unit => forbiddenGraph F hF hk q hq)
        (fun i => (T i).join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one) :=
  ⟨fun h => h.join_of_profileRepresentation hrep F hF hk q hq M,
    stableRelativeTo_data_of_join F hF hk q hq M T⟩

/-- Conditional forward inequality for minimum fixed-template numbers,
including infinity. The optimizing masses are constructed internally. -/
theorem fixedTemplateStabilityNumber_forbiddenGraph_le_of_profileRepresentation
    (hrep : limitProfiles k ⊆ kernelProfiles k)
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q) :
    fixedTemplateStabilityNumber (fun _ : Unit => forbiddenGraph F hF hk q hq) ≤
      fixedTemplateStabilityNumber F := by
  by_cases hex : ∃ t, ∃ T : Fin t → FiniteWeightedTemplate k, StableRelativeTo F T
  · obtain ⟨T, hT⟩ := Nat.find_spec hex
    have hjoin := hT.join_of_profileRepresentation hrep F hF hk q hq
      (optimalJoinMasses F hF hk q hq)
    calc
      _ ≤ (Nat.find hex : ℕ∞) := fixedTemplateStabilityNumber_le_of_stableRelativeTo hjoin
      _ = fixedTemplateStabilityNumber F := by
        simp only [fixedTemplateStabilityNumber, dite_eq_left hex]
  · rw [(fixedTemplateStabilityNumber_eq_top_iff F).mpr hex]
    exact le_top

/-- Conditional equality of the minimum fixed-template numbers. This is the
full fixed-template number assertion as an implication from the explicit representation premise.
The unconditional public endpoint is in `FixedTemplateTransfer`. -/
theorem fixedTemplateStabilityNumber_forbiddenGraph_eq_of_profileRepresentation
    (hrep : limitProfiles k ⊆ kernelProfiles k)
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q) :
    fixedTemplateStabilityNumber (fun _ : Unit => forbiddenGraph F hF hk q hq) =
      fixedTemplateStabilityNumber F :=
  le_antisymm
    (fixedTemplateStabilityNumber_forbiddenGraph_le_of_profileRepresentation hrep F hF hk q hq)
    (fixedTemplateStabilityNumber_le_forbiddenGraph F hF hk q hq)

end SingletonTransfer.Structure
