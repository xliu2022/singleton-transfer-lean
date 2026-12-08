module

public import SingletonTransfer.Structure.KernelProfileClosure
public import SingletonTransfer.Structure.ApproximationCompactness
public import SingletonTransfer.Structure.FiniteRecoveryOfKernelLimit
public import SingletonTransfer.Structure.StabilityForwardOfKernelLimit
public import SingletonTransfer.Structure.StabilityReverse

/-!
# Conditional finite recovery and ordinary stability transfer

This file retains the conditional assembly from the genuine representation
inclusion `limitProfiles (r+3) ⊆ kernelProfiles (r+3)`. The inclusion is now
proved in `ProfileKernelRepresentation`, and `FiniteRecoveryAndStability`
discharges it in the unconditional public statements. The argument here
remains useful as an independent modular implication.

Under that sole additional foundation, the already proved profile compactness,
actual finite recovery, actual resizing, and per-order comparison arguments
give the full sequential and epsilon--delta conclusions.  No partition,
recovery-loss, spectral, or target-stability assumption is added.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon MeasureTheory Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u v
variable {r q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Conditional on the explicit representation inclusion, every
near-extremal sequence has the actual finite canonical approximation conclusion. -/
theorem finiteCanonicalApproximation_sequential_assuming_representation
    (hrep : limitProfiles (r + 3) ⊆ kernelProfiles (r + 3))
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (r + 3) C ≤ q) :
    let M := optimalJoinMasses F hF (by omega) q hq
    SequentialApproximation (fun _ : Unit => forbiddenGraph F hF (by omega) q hq)
      (fun ε _ G => FiniteCanonicalApproximation F (forbiddenGraph F hF (by omega) q hq)
        q (OrdinaryDensity.density F) M.dataMass M.rootMass ε G) := by
  dsimp only
  let M := optimalJoinMasses F hF (by omega) q hq
  apply sequentialApproximation_of_homConvergent
  intro N G hG p hp hlim ε hε
  obtain ⟨Ω, m, μ, hμ, W, hW⟩ := hrep hp
  let : MeasurableSpace Ω := m
  let : IsProbabilityMeasure μ := hμ
  have hkernel : ∀ A : FiniteGraph (r + 3),
      Tendsto (fun j => finiteHomDensity A (G j)) atTop (nhds (W.homDensity μ A.2)) := by
    intro A
    have he := congrArg Subtype.val (congrFun hW A)
    change W.homDensity μ A.2 = (p A : ℝ) at he
    rw [he]
    exact hlim A
  exact eventually_finiteCanonicalApproximation_of_kernelLimit F hF hq M G hG W μ hkernel ε hε

/-- The same conditional recovery statement, applied to an arbitrary actual
near-extremal sequence without asking the caller to supply a kernel limit. -/
theorem eventually_finiteCanonicalApproximation_assuming_representation
    (hrep : limitProfiles (r + 3) ⊆ kernelProfiles (r + 3))
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (r + 3) C ≤ q)
    {N : ℕ → ℕ} (G : ∀ j, KGraph (r + 3) (Fin (N j)))
    (hG : NearExtremal (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) N G) :
    let M := optimalJoinMasses F hF (by omega) q hq
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      FiniteCanonicalApproximation F (forbiddenGraph F hF (by omega) q hq)
        q (OrdinaryDensity.density F) M.dataMass M.rootMass ε (G j) :=
  finiteCanonicalApproximation_sequential_assuming_representation hrep F hF q hq N G hG

/-- Conditional uniform epsilon--delta recovery, with actual finite output
graphs and raw part-size and unordered-edge edit bounds. -/
theorem finiteCanonicalApproximation_uniform_assuming_representation
    (hrep : limitProfiles (r + 3) ⊆ kernelProfiles (r + 3))
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (r + 3) C ≤ q) :
    let M := optimalJoinMasses F hF (by omega) q hq
    UniformApproximation (fun _ : Unit => forbiddenGraph F hF (by omega) q hq)
      (fun ε _ G => FiniteCanonicalApproximation F (forbiddenGraph F hF (by omega) q hq)
        q (OrdinaryDensity.density F) M.dataMass M.rootMass ε G) := by
  have hseq := finiteCanonicalApproximation_sequential_assuming_representation hrep F hF q hq
  have hnum := proposition_2_3.{u, v, 0} F hF (by omega) q hq
  exact hseq.uniform (fun _ => hnum.2.2.2.2.1)

/-- Conditional forward transfer for the manuscript's ordinary stability
definition, with arbitrary comparison graphs selected separately at each order. -/
theorem stableWith_forbiddenGraph_assuming_representation
    (hrep : limitProfiles (r + 3) ⊆ kernelProfiles (r + 3))
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (r + 3) C ≤ q) {t : ℕ}
    (hstable : StableWith F t) :
    StableWith (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) t := by
  obtain ⟨ht, T, hT⟩ := hstable
  let M := optimalJoinMasses F hF (by omega) q hq
  have hqpos : 0 < q := lt_of_lt_of_le (by omega : 0 < r + 3)
    (proposition_2_3.{u, v, 0} F hF (by omega) q hq).1
  let U := joinedStabilityComparisons M hqpos T
  have hseq : SequentialApproximation
      (fun _ : Unit => forbiddenGraph F hF (by omega) q hq)
      (fun ε n G => comparisonDistance (U n) G < ε) := by
    apply sequentialApproximation_of_homConvergent
    intro N G hG p hp hlim ε hε
    obtain ⟨Ω, m, μ, hμ, W, hW⟩ := hrep hp
    let : MeasurableSpace Ω := m
    let : IsProbabilityMeasure μ := hμ
    have hkernel : ∀ A : FiniteGraph (r + 3),
        Tendsto (fun j => finiteHomDensity A (G j)) atTop (nhds (W.homDensity μ A.2)) := by
      intro A
      have he := congrArg Subtype.val (congrFun hW A)
      change W.homDensity μ A.2 = (p A : ℝ) at he
      rw [he]
      exact hlim A
    exact (tendsto_joinedStabilityComparisons_of_kernelLimit F hF hq M T ht hT
      G hG W μ hkernel hqpos).eventually (gt_mem_nhds hε)
  refine ⟨ht, U, ?_⟩
  intro N G hG
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun j => ha.trans_le (comparisonDistance_nonneg (U (N j)) (G j))
  · intro ε hε
    exact hseq N G hG ε hε

/-- Under the single representation hypothesis, ordinary finite stability
transfers in both directions.  The reverse direction is unconditional. -/
theorem stableWith_iff_assuming_representation
    (hrep : limitProfiles (r + 3) ⊆ kernelProfiles (r + 3))
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (r + 3) C ≤ q) (t : ℕ) :
    StableWith F t ↔ StableWith (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) t :=
  ⟨stableWith_forbiddenGraph_assuming_representation hrep F hF q hq,
    stableWith_data_of_forbiddenGraph F hF (by omega) q hq⟩

/-- Conditional equality of the ordinary stability numbers, including infinity.
The representation inclusion remains an explicit argument in this adapter. -/
theorem stabilityNumber_eq_assuming_representation
    (hrep : limitProfiles (r + 3) ⊆ kernelProfiles (r + 3))
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (r + 3) C ≤ q) :
    stabilityNumber F =
      stabilityNumber (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) :=
  stabilityNumber_eq_of_stableWith_iff F (fun _ : Unit => forbiddenGraph F hF (by omega) q hq)
    (stableWith_iff_assuming_representation hrep F hF q hq)

end SingletonTransfer.Structure
