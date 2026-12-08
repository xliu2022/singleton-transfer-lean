module

public import SingletonTransfer.Structure.NearCompleteSeedOptimum
public import SingletonTransfer.Structure.MultiColorabilityDensity
public import SingletonTransfer.Structure.InfiniteTemplateStability

/-!
# Actual finite families and separated extremal realizations for every list size

The forbidden family contains the bounded small graphs mapping to none of
the explicitly constructed near-complete templates.  Its density is computed
from the proved Lagrangian theorem.  Canonical finite realizations supply
genuine near-extremal sequences with distinct homomorphism limits, and hence
the stability number is at least the requested list size.

The upper stability bound is not asserted in this module; it requires the
separate classification and recovery of all near-extremal graphs.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.NearCompleteSeeds

open KGraph Palette Filter
open scoped Topology

attribute [local irreducible] chosenLength chosenOrder

@[simp] theorem templateFamily_classCount (t : ℕ) (i : Fin t) :
    (templateFamily t i).classCount = chosenOrder t := rfl

theorem templateFamily_palette (t : ℕ) (i : Fin t) :
    (templateFamily t i).palette = (graphFamily t i).toPalette := rfl

abbrev ForbiddenIndex (t : ℕ) := MultiColorability.Index (graphFamily t)

abbrev ForbiddenVertex {t : ℕ} (i : ForbiddenIndex t) := MultiColorability.Vertex i

def forbiddenFamily (t : ℕ) (i : ForbiddenIndex t) : KGraph 3 (ForbiddenVertex i) :=
  MultiColorability.family (graphFamily t) i

theorem forbiddenIndex_nonempty (t : ℕ) : Nonempty (ForbiddenIndex t) :=
  MultiColorability.nonemptyIndex (graphFamily t) (by have h := chosenOrder_ge t; omega)

theorem forbiddenFamily_edges_nonempty (t : ℕ) (ht : 0 < t) :
    ∀ i, (forbiddenFamily t i).edges.Nonempty := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  exact MultiColorability.family_edges_nonempty (graphFamily t) (chosenOrder_pos t)

theorem density_forbiddenFamily (t : ℕ) (ht : 0 < t) :
    OrdinaryDensity.density (forbiddenFamily t) = commonDensity t := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  exact MultiColorability.density_family (graphFamily t) (chosenOrder_pos t)
    (commonDensity t) (graphFamily_lagrangian t)

theorem graphFamily_homFree (t : ℕ) (i : Fin t) :
    HomFreeFamily (forbiddenFamily t) (graphFamily t i) :=
  MultiColorability.template_homFree (graphFamily t) i

theorem templateFamily_realization_homFree (t : ℕ) (i : Fin t) (n : ℕ) :
    HomFreeFamily (forbiddenFamily t) ((templateFamily t i).realization n) :=
  (templateFamily t i).realization_homFreeFamily_of_graph (graphFamily t i) rfl
    (forbiddenFamily t) (graphFamily_homFree t i) n

set_option backward.isDefEq.respectTransparency false in
theorem templateFamily_realizations_nearExtremal (t : ℕ) (ht : 0 < t) (i : Fin t) :
    NearExtremal (forbiddenFamily t) id (templateFamily t i).realization := by
  apply (templateFamily t i).realizations_nearExtremal_of_graph_extremal
    (graphFamily t i) rfl (forbiddenFamily t) (graphFamily_homFree t i)
  exact (templateFamily_weightedValue t i).trans (density_forbiddenFamily t ht).symm

/-- The genuine forbidden family already has at least `t` distinct extremal modes. -/
theorem le_stabilityNumber_forbiddenFamily (t : ℕ) (ht : 0 < t) :
    (t : ℕ∞) ≤ stabilityNumber (forbiddenFamily t) := by
  exact le_stabilityNumber_of_distinct_profile_limits (forbiddenFamily t)
    (fun i => (templateFamily t i).profile) (templateFamily_profile_injective t)
    (fun i n => (templateFamily t i).realization n)
    (templateFamily_realizations_nearExtremal t ht)
    (fun i A => (templateFamily t i).tendsto_finiteHomDensity_realization A)

end SingletonTransfer.Structure.NearCompleteSeeds
