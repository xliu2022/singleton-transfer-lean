module

public import SingletonTransfer.Structure.F5Density
public import SingletonTransfer.Structure.TemplateFreeRealization

/-!
# Actual balanced tripartite templates and free extremal realizations

The construction has exactly three equally weighted classes, with a triple
allowed precisely when it uses all three classes. Its canonical finite
realizations are genuinely F₅-hom-free at every order and form an actual
near-extremal sequence. This does not assert the still-unproved stability
of every near-extremal F₅-free graph.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Constructions

open KGraph Structure Palette Filter
open scoped Topology

/-- The complete tripartite array with equal class weights. -/
def balancedTripartiteTemplate : FiniteWeightedTemplate 3 where
  classCount := 3
  palette := (edgeGraph 3).toPalette
  symmetric := (edgeGraph 3).toPalette_symmetric
  weight := fun _ => 1 / 3
  positive := fun _ => by norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]

theorem balancedTripartiteTemplate_homFree (n : ℕ) :
    (balancedTripartiteTemplate.realization n).HomFree f5 := by
  apply edgeGraph_three_homFree_f5.precomp
  exact Hom.ofPalette (balancedTripartiteTemplate.realizePaletteProjection
    (balancedTripartiteTemplate.canonicalLabel n))

theorem balancedTripartiteTemplate_edge_profile :
    (balancedTripartiteTemplate.profile (edgeTest 3) : ℝ) = (2 / 9 : ℝ) := by
  change finiteHomDensity (edgeTest 3) (edgeGraph 3) = _
  rw [finiteHomDensity_edgeTest]
  exact uniformValue_edgeGraph_three

theorem tendsto_uniformValue_balancedTripartiteTemplate :
    Tendsto (fun n => (balancedTripartiteTemplate.realization n).uniformValue)
      atTop (𝓝 (2 / 9 : ℝ)) := by
  have h := balancedTripartiteTemplate.tendsto_finiteHomDensity_realization (edgeTest 3)
  simpa only [finiteHomDensity_edgeTest, balancedTripartiteTemplate_edge_profile] using h

/-- A genuine near-extremal F₅-free construction at every integer order. -/
theorem balancedTripartiteTemplate_nearExtremal :
    NearExtremal (fun _ : Unit => f5) id balancedTripartiteTemplate.realization := by
  refine ⟨tendsto_id, fun n _ => (balancedTripartiteTemplate_homFree n).free, ?_⟩
  rw [density_f5]
  exact tendsto_uniformValue_balancedTripartiteTemplate

theorem balancedTripartiteTemplate_approached :
    ApproachedTemplate (fun _ : Unit => f5) balancedTripartiteTemplate := by
  refine ⟨id, balancedTripartiteTemplate.realization, balancedTripartiteTemplate_nearExtremal, ?_⟩
  simpa only [id_eq, editDistance_self] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

end SingletonTransfer.Constructions
