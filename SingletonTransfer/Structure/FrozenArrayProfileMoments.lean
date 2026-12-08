module

public import SingletonTransfer.Structure.ArrayGraphEvents
public import SingletonTransfer.Structure.FrozenArrayMarginals
public import SingletonTransfer.Structure.DissociatedArrayRepresentation
public import SingletonTransfer.Structure.InducedProfileInfiniteMoments

/-!
# All finite graph moments of the actual frozen array model

The entire frozen ranked-array law is restricted along a genuine finite
vertex embedding. Its all-edges-true event pulls back to the already proved
graph moment of the actual infinite graph law. The argument retains every
vertex, including isolated vertices. Canonical finite test normalization
preserves every limit-profile coordinate by continuity from finite kernels.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open MeasureTheory Function
open scoped unitInterval

variable {k : ℕ}

/-- Replacing the labels of an already finite graph by the canonical
`finiteTestOf` labels does not change its coordinate in any limit profile. -/
theorem profile_finiteTestOf (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (A : FiniteGraph k) : (p (finiteTestOf A.2) : ℝ) = (p A : ℝ) := by
  have hc : IsClosed {p : HomProfile k |
      (p (finiteTestOf A.2) : ℝ) = (p A : ℝ)} :=
    isClosed_eq (continuous_profile_coordinate _) (continuous_profile_coordinate _)
  apply closure_minimal (t := {p : HomProfile k |
    (p (finiteTestOf A.2) : ℝ) = (p A : ℝ)}) ?_ hc hp
  rintro _ ⟨n, hn, G, rfl⟩
  change finiteHomDensity (finiteTestOf A.2) G = finiteHomDensity A G
  rw [← finiteGraphTemplate_homDensity G hn (finiteTestOf A.2),
    ← finiteGraphTemplate_homDensity G hn A]
  exact homDensity_finiteTestOf (finiteGraphTemplate G hn).kernel
    (finiteGraphTemplate G hn).measure A.2

namespace InducedProfile

open ExchangeableArray

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The finite all-edge event pulls back to precisely the original
infinite graph's hom event under an actual vertex embedding. -/
theorem preimage_allEdgesTrue_liftUniformArray (f : V ↪ ℕ) (G : KGraph k V) :
    (relabel f ∘ liftUniformArray) ⁻¹' allEdgesTrue G = homEvent f (coordinates G) := by
  ext x
  constructor
  · intro hx e he
    have h := hx ⟨e.val, (mem_coordinates G e).mp he⟩
    change liftUniformArray x (uniformFace (edgeMap f e)) = true at h
    simpa only [liftUniformArray_uniformFace] using h
  · intro hx e
    have h := hx ⟨e.val, G.uniform e.val e.property⟩
      ((mem_coordinates G _).mpr e.property)
    change liftUniformArray x
      (uniformFace (edgeMap f ⟨e.val, G.uniform e.val e.property⟩)) = true
    rw [liftUniformArray_uniformFace]
    exact h

/-- Exact all-edge probability in every finite marginal of a frozen model
whose complete ranked law is the actual graph-profile law. -/
theorem frozenSampleLaw_allEdgesTrue (M : SubsetArrayModel k Bool) (a : I)
    (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (hM : M.frozenSampleLaw a ℕ = rankedGraphLaw p hp) (G : KGraph k V) :
    M.frozenSampleLaw a V (allEdgesTrue G) = ENNReal.ofReal (p (finiteTestOf G)) := by
  let f : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  rw [← M.frozenSampleLaw_map_relabel a f, hM, rankedGraphLaw,
    Measure.map_map (measurable_relabel f) measurable_liftUniformArray,
    Measure.map_apply ((measurable_relabel f).comp measurable_liftUniformArray)
      (measurableSet_allEdgesTrue G),
    preimage_allEdgesTrue_liftUniformArray]
  exact infiniteGraphLaw_graphMoment p hp f G

/-- The real-valued all-edge moment, with no loss from extended-real
probability notation. -/
theorem frozenSampleLaw_real_allEdgesTrue (M : SubsetArrayModel k Bool) (a : I)
    (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (hM : M.frozenSampleLaw a ℕ = rankedGraphLaw p hp) (G : KGraph k V) :
    (M.frozenSampleLaw a V).real (allEdgesTrue G) = (p (finiteTestOf G) : ℝ) := by
  rw [measureReal_def, frozenSampleLaw_allEdgesTrue M a p hp hM G,
    ENNReal.toReal_ofReal (p (finiteTestOf G)).property.1]

omit [Fintype V] [DecidableEq V] in
/-- Every original finite profile coordinate, including all isolated
vertices, is exactly the all-edge moment of the actual frozen model. -/
theorem frozenSampleLaw_real_allEdgesTrue_finiteGraph
    (M : SubsetArrayModel k Bool) (a : I) (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (hM : M.frozenSampleLaw a ℕ = rankedGraphLaw p hp) (A : FiniteGraph k) :
    (M.frozenSampleLaw a (Fin A.1)).real (allEdgesTrue A.2) = (p A : ℝ) :=
  (frozenSampleLaw_real_allEdgesTrue M a p hp hM A.2).trans (profile_finiteTestOf p hp A)

end InducedProfile

end SingletonTransfer.Structure
