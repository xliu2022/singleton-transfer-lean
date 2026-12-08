module

public import SingletonTransfer.Structure.GammaSeedRealizations
public import SingletonTransfer.Structure.GammaSeedDiamond
public import SingletonTransfer.Structure.BoundedColorabilityDensity
public import SingletonTransfer.Structure.StabilityNumberAttainment

/-!
# An actual single three-graph with infinite stability number

The forbidden family is the actual finite set of all non-Gamma-colorable
three-graphs on at most 28 vertices. Its density is `2/9`, and the explicit
positive optimizing Gamma weights yield infinitely many distinct diamond
moments. The canonical finite realizations are genuinely hom-free and
near-extremal. Finite comparison lists therefore cannot be stable.
The proved finite-family transfer then constructs one finite three-graph
with the same infinite stability number.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open KGraph Palette

namespace GammaSeed

local instance : Nonempty (BoundedColorability.Index graph) :=
  BoundedColorability.nonemptyIndex graph (by decide)

/-- The actual bounded non-colorability family has density exactly `2/9`. -/
theorem density_forbiddenFamily :
    OrdinaryDensity.density (BoundedColorability.family graph) = (2 / 9 : ℝ) :=
  (BoundedColorability.density_family graph (by decide)).trans lagrangian_graph

/-- All parameters give actual near-extremal finite sequences for this
specific forbidden family. -/
theorem template_nearExtremal {u : ℝ} (hu : 0 < u) (hu' : u < 1 / 6) :
    NearExtremal (BoundedColorability.family graph) id
      (template u hu hu').realization := by
  apply (template u hu hu').realizations_nearExtremal_of_graph_extremal
    graph rfl (BoundedColorability.family graph)
    (BoundedColorability.template_homFree graph)
  exact (weightedValue_weight u).trans density_forbiddenFamily.symm

/-- One fixed actual source graph separates all members of the selected
infinite family of homomorphism profiles. -/
theorem templateSequence_profile_injective :
    Function.Injective (fun n => (templateSequence n).profile) := by
  intro m n h
  apply parameter_injective
  have he := congrArg (fun p : HomProfile 3 => (p diamondTest : ℝ)) h
  change homDensity diamond.toPalette graph.toPalette (weight (parameter m)) =
    homDensity diamond.toPalette graph.toPalette (weight (parameter n)) at he
  rw [homDensity_diamond_weight, homDensity_diamond_weight] at he
  exact diamondPolynomial_injective (parameter_lt m) (parameter_lt n) he

/-- This is an unconditional, concrete finite-family seed with infinite
ordinary stability number. No stability or representation premise remains. -/
theorem stabilityNumber_forbiddenFamily :
    stabilityNumber (BoundedColorability.family graph) = ⊤ :=
  stabilityNumber_eq_top_of_injective_template_profiles
    (BoundedColorability.family graph) templateSequence
    templateSequence_profile_injective
    (fun n => template_nearExtremal (parameter_pos n) (parameter_lt n))

/-- The actual finite single forbidden three-graph supplied by the proved
transfer construction, normalized to a vertex set `Fin n`. -/
def singleInfinityGraph : FiniteGraph 3 :=
  stabilitySingleThreeGraph (BoundedColorability.family graph)
    (BoundedColorability.family_edges_nonempty graph (by decide))

theorem singleInfinityGraph_edges_nonempty : singleInfinityGraph.2.edges.Nonempty :=
  stabilitySingleThreeGraph_edges_nonempty (BoundedColorability.family graph)
    (BoundedColorability.family_edges_nonempty graph (by decide))

/-- The explicit finite construction really has infinite stability number. -/
theorem stabilityNumber_singleInfinityGraph :
    stabilityNumber (fun _ : Unit => singleInfinityGraph.2) = ⊤ :=
  (stabilityNumber_stabilitySingleThreeGraph (BoundedColorability.family graph)
    (BoundedColorability.family_edges_nonempty graph (by decide))).trans
      stabilityNumber_forbiddenFamily

end GammaSeed

/-- A single nonempty finite three-graph with infinite ordinary stability
number exists, with every seed input proved from actual finite graphs. -/
theorem exists_single_threeGraph_stabilityNumber_top :
    ∃ (n : ℕ) (H : KGraph 3 (Fin n)), H.edges.Nonempty ∧
      stabilityNumber (fun _ : Unit => H) = ⊤ :=
  ⟨GammaSeed.singleInfinityGraph.1, GammaSeed.singleInfinityGraph.2,
    GammaSeed.singleInfinityGraph_edges_nonempty,
    GammaSeed.stabilityNumber_singleInfinityGraph⟩

/-- The infinity case of the spectrum needs no external input. Only the
finite finite-family attainment results remain explicit here. -/
theorem corollary_1_2_from_finite_attainment
    (hfinite : ∀ t : ℕ∞, 0 < t → t < ⊤ →
      ∃ m : ℕ, 0 < m ∧ ∃ F : Fin m → FiniteGraph 3,
        (∀ i, (F i).2.edges.Nonempty) ∧ stabilityNumber (fun i => (F i).2) = t) :
    ∀ t : ℕ∞, 0 < t → ∃ (n : ℕ) (H : KGraph 3 (Fin n)), H.edges.Nonempty ∧
      stabilityNumber (fun _ : Unit => H) = t := by
  intro t ht
  by_cases htop : t = ⊤
  · subst t
    exact exists_single_threeGraph_stabilityNumber_top
  · exact single_threeGraph_attainment_of_finiteFamily t
      (hfinite t ht (lt_top_iff_ne_top.mpr htop))

end SingletonTransfer.Structure
