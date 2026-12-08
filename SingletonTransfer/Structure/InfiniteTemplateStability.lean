module

public import SingletonTransfer.Structure.TemplateStabilitySeparation
public import SingletonTransfer.Structure.TemplateFreeRealization

/-!
# Infinitely many actual extremal template limits force infinite stability number

The canonical finite realizations provide a common order for every template.
Finite profile separation therefore rules out every finite comparison list.
For templates supported on an actual finite hypergraph, a genuine homomorphism
into that graph also proves freeness of every realization.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open KGraph Palette Filter
open scoped Topology

universe u v
variable {k : ℕ} {ι : Type u} {C : ι → Type v}

/-- The weighted one-edge homomorphism density is exactly the actual edge
polynomial, with the same ordered-tuple normalization. -/
theorem homDensity_edgeGraph_weighted {m : ℕ}
    (G : KGraph k (Fin m)) (w : Fin m → ℝ) :
    homDensity (edgeGraph k).toPalette G.toPalette w =
      weightedValue G.toPalette w := by
  unfold homDensity
  rw [homFunctions_edgeGraph]
  rfl

namespace FiniteWeightedTemplate

/-- Every canonical realization maps into its actual supporting graph. -/
def realizationHom (T : FiniteWeightedTemplate k)
    (G : KGraph k (Fin T.classCount)) (hpalette : T.palette = G.toPalette)
    (n : ℕ) : KGraph.Hom (T.realization n) G := by
  apply KGraph.Hom.ofPalette
  rw [← hpalette]
  exact T.realizePaletteProjection (T.canonicalLabel n)

theorem realization_homFreeFamily_of_graph (T : FiniteWeightedTemplate k)
    (G : KGraph k (Fin T.classCount)) (hpalette : T.palette = G.toPalette)
    (F : ∀ i, KGraph k (C i)) (hG : HomFreeFamily F G) (n : ℕ) :
    HomFreeFamily F (T.realization n) :=
  fun i => (hG i).precomp (T.realizationHom G hpalette n)

/-- A hom-free finite support and an extremal edge polynomial give a genuine
near-extremal sequence at all integer orders. -/
theorem realizations_nearExtremal_of_graph_extremal
    (T : FiniteWeightedTemplate k) (G : KGraph k (Fin T.classCount))
    (hpalette : T.palette = G.toPalette) (F : ∀ i, KGraph k (C i))
    (hG : HomFreeFamily F G)
    (hvalue : weightedValue G.toPalette T.weight = OrdinaryDensity.density F) :
    NearExtremal F id T.realization := by
  refine ⟨tendsto_id,
    fun n => (T.realization_homFreeFamily_of_graph G hpalette F hG n).free, ?_⟩
  have h := T.tendsto_finiteHomDensity_realization (edgeTest k)
  simp only [finiteHomDensity_edgeTest] at h
  have he : (T.profile (edgeTest k) : ℝ) = OrdinaryDensity.density F := by
    change homDensity (edgeGraph k).toPalette T.palette T.weight = _
    rw [hpalette, homDensity_edgeGraph_weighted, hvalue]
  rwa [he] at h

end FiniteWeightedTemplate

/-- Countably many distinct limits of actual near-extremal template
realizations exclude every finite stable comparison list. -/
theorem stabilityNumber_eq_top_of_injective_template_profiles
    (F : ∀ i, KGraph k (C i)) (T : ℕ → FiniteWeightedTemplate k)
    (hinj : Function.Injective (fun n => (T n).profile))
    (hT : ∀ n, NearExtremal F id (T n).realization) :
    stabilityNumber F = ⊤ := by
  apply (stabilityNumber_eq_top_iff F).mpr
  rintro ⟨s, hs⟩
  have hbound := StableWith.card_le_of_distinct_profile_limits hs
    (fun a : Fin (s + 1) => (T a.val).profile)
    (fun a b h => Fin.ext (hinj h))
    (fun a n => (T a.val).realization n)
    (fun a => hT a.val)
    (fun a A => (T a.val).tendsto_finiteHomDensity_realization A)
  omega

end SingletonTransfer.Structure
