module

public import SingletonTransfer.Constructions.MixedCSPTestability
public import SingletonTransfer.Constructions.CSPWeightedViolations
public import SingletonTransfer.Regularity.UnaryWeightApproximation

/-!
# Mixed-arity satisfiability testing for arbitrary real variable weights

The cutoff precedes the number of variables and their probability law.
Actual uniform clones admit a common near-satisfying assignment; independent
fibre representatives pull it back without loss. A finite closed union of
assignment choices then extends the result to every real probability law.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open Filter Regularity Regularity.UnaryPartition Reduced.Sampling
open scoped Topology

/-- A single actual labelling has small total weighted error at every bounded
arity, with one local cutoff fixed before the probability space. -/
theorem exists_weighted_mixed_local_satisfiability_bound
    (h q : ℕ) (hh : 0 < h) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, ∀ μ : Fin m → ℝ,
      Palette.IsProbabilityWeight μ →
      ∀ C : MixedSystem h (Fin m) (Fin q), C.LocallySatisfiable M →
        ∃ σ : Fin m → Fin q, C.weightedViolations μ σ ≤ ε := by
  obtain ⟨M, hM, htest⟩ := exists_mixed_local_satisfiability_bound h q hh hq hε
  refine ⟨M, hM, ?_⟩
  intro m μ hμ C hC
  obtain ⟨n, labels, hn, hlim⟩ := exists_unary_weight_approximation μ hμ 1
  let P : ∀ j : ℕ, UnaryPartition (Fin (n j)) := fun j => ⟨m, labels j⟩
  have hwlim : Tendsto (fun j => (P j).labelMass) atTop (𝓝 μ) :=
    tendsto_pi_nhds.mpr hlim
  have hassign : ∀ j, ∃ σ : Fin m → Fin q, C.weightedViolations (P j).labelMass σ ≤ ε := by
    intro j
    let : Nonempty (Fin (n j)) := ⟨⟨0, (hn j).2⟩⟩
    obtain ⟨τ, hτ⟩ := htest (Fin (n j)) (C.clone (P j).label) (hC.clone (P j).label)
    apply exists_mixed_labelling_of_clone (P j) C τ
    simpa only [MixedSystem.weightedViolations_uniform] using hτ
  exact (MixedSystem.isClosed_exists_weightedViolations_le C ε).mem_of_tendsto hwlim
    (Filter.Eventually.of_forall hassign)

end SingletonTransfer.FiniteCSP
