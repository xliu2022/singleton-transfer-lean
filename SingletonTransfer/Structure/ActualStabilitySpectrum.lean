module

public import SingletonTransfer.Structure.NearCompleteSeedStability
public import SingletonTransfer.Structure.GammaStabilityInfinity

/-!
# The complete positive stability spectrum for one finite three-graph

Every positive finite value is attained by the actual bounded
non-colorability family of the explicit near-complete templates.  The proved
finite-family transfer produces a single three-graph of the same stability
number.  Together with the actual Gamma construction for infinity, this proves
the full spectrum without a literature, representation, or stability input.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open KGraph

namespace NearCompleteSeeds

local instance (t : ℕ) : Nonempty (ForbiddenIndex t) := forbiddenIndex_nonempty t

/-- A concrete finite single forbidden three-graph attaining the requested
positive finite stability number, with vertex set normalized to `Fin n`. -/
def singleFiniteGraph (t : ℕ) (ht : 0 < t) : FiniteGraph 3 :=
  stabilitySingleThreeGraph (forbiddenFamily t) (forbiddenFamily_edges_nonempty t ht)

theorem singleFiniteGraph_edges_nonempty (t : ℕ) (ht : 0 < t) :
    (singleFiniteGraph t ht).2.edges.Nonempty :=
  stabilitySingleThreeGraph_edges_nonempty (forbiddenFamily t)
    (forbiddenFamily_edges_nonempty t ht)

/-- The actual single forbidden graph has exactly the requested number;
all finite seeds and both stability bounds have already been proved. -/
theorem stabilityNumber_singleFiniteGraph (t : ℕ) (ht : 0 < t) :
    stabilityNumber (fun _ : Unit => (singleFiniteGraph t ht).2) = (t : ℕ∞) :=
  (stabilityNumber_stabilitySingleThreeGraph (forbiddenFamily t)
    (forbiddenFamily_edges_nonempty t ht)).trans (stabilityNumber_forbiddenFamily t ht)

end NearCompleteSeeds

/-- Every positive natural number is attained by a nonempty finite
single forbidden three-graph. -/
theorem exists_single_threeGraph_stabilityNumber_nat (t : ℕ) (ht : 0 < t) :
    ∃ (n : ℕ) (H : KGraph 3 (Fin n)), H.edges.Nonempty ∧
      stabilityNumber (fun _ : Unit => H) = (t : ℕ∞) :=
  ⟨(NearCompleteSeeds.singleFiniteGraph t ht).1,
    (NearCompleteSeeds.singleFiniteGraph t ht).2,
    NearCompleteSeeds.singleFiniteGraph_edges_nonempty t ht,
    NearCompleteSeeds.stabilityNumber_singleFiniteGraph t ht⟩

/-- Corollary 1.2: every positive extended natural number occurs as the
ordinary stability number of an actual nonempty finite single three-graph.
All finite values and infinity are supplied by proved constructions. -/
theorem corollary_1_2 (t : ℕ∞) (ht : 0 < t) :
    ∃ (n : ℕ) (H : KGraph 3 (Fin n)), H.edges.Nonempty ∧
      stabilityNumber (fun _ : Unit => H) = t := by
  by_cases htop : t = ⊤
  · subst t
    exact exists_single_threeGraph_stabilityNumber_top
  · lift t to ℕ using htop
    exact exists_single_threeGraph_stabilityNumber_nat t (by exact_mod_cast ht)

end SingletonTransfer.Structure
