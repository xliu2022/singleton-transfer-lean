module

public import SingletonTransfer.Structure.Hypergraphon
public import SingletonTransfer.Structure.SamplingCoordinates
public import SingletonTransfer.Structure.SamplingPositivity
public import Mathlib.Tactic

/-!
# Restriction and embedding monotonicity for actual hypergraphon samples

The coordinate projection preserves the product probability law and reuses
all shared subset coordinates. Kernel symmetry removes the arbitrary ordering
of a finite edge. This proves density monotonicity under graph embeddings.
-/

@[expose] public section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling
open scoped ENNReal BigOperators unitInterval

universe u v w
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {U : Type v} {V : Type w} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem mapAuxFace_injective (f : U ↪ V) : Function.Injective (mapAuxFace (k := k) f) := by
  intro s t h
  apply Subtype.ext
  exact Finset.map_injective f (congrArg Subtype.val h)

/-- Face restriction is itself an injective choice of coordinates. -/
def auxFaceEmbedding (f : U ↪ V) : AuxFace k U ↪ AuxFace k V :=
  ⟨mapAuxFace f, mapAuxFace_injective f⟩

/-- Restricting labels in a hypergraphon sample has precisely the law of the
smaller sample, with all overlapping faces correctly shared. -/
theorem measurePreserving_restrict (μ : Measure Ω) [IsProbabilityMeasure μ] (f : U ↪ V) :
    MeasurePreserving (restrict (k := k) (Ω := Ω) f)
      (coordinateMeasure μ) (coordinateMeasure μ) := by
  exact (measurePreserving_coordinateRestriction (fun _ : V => μ) f).prod
    (measurePreserving_coordinateRestriction (fun _ : AuxFace k V => (volume : Measure I))
      (auxFaceEmbedding f))

theorem integral_restrict (μ : Measure Ω) [IsProbabilityMeasure μ] (f : U ↪ V)
    {g : Coordinates k U Ω → ℝ} (hg : Measurable g) :
    (∫ x, g (restrict f x) ∂coordinateMeasure μ) = ∫ y, g y ∂coordinateMeasure μ := by
  have hm := measurePreserving_restrict (k := k) μ f
  rw [← hm.map_eq]
  exact (integral_map_of_stronglyMeasurable hm.measurable hg.stronglyMeasurable).symm

omit [Fintype V] in
theorem tupleEdge_edgeEmbedding (e : EdgeSet k V) :
    KGraph.tupleEdge (edgeEmbedding e) = e.val :=
  KGraph.tupleEdge_equiv e.val (Finset.equivFinOfCardEq e.property).symm

omit [Fintype V] in
/-- Edge evaluation is independent of the chosen bijective enumeration. -/
theorem edgeValue_eq_of_enumeration (W : Hypergraphon k Ω) (e : EdgeSet k V)
    (g : Fin k ↪ V) (hg : KGraph.tupleEdge g = e.val) (x : Coordinates k V Ω) :
    W.edgeValue e x = W.value (restrict g x) := by
  obtain ⟨perm, hperm⟩ := KGraph.exists_perm_of_tupleEdge_eq (edgeEmbedding e).injective
    ((tupleEdge_edgeEmbedding e).trans hg.symm)
  have he : perm.toEmbedding.trans (edgeEmbedding e) = g := by
    ext i
    exact congrFun hperm i
  simpa only [restrict_comp, he, edgeValue] using
    (W.symmetric perm (restrict (edgeEmbedding e) x)).symm

omit [Fintype U] [Fintype V] in
/-- The same edge evaluated before or after an injective label restriction. -/
theorem edgeValue_restrict (W : Hypergraphon k Ω) (f : U ↪ V) (e : EdgeSet k U)
    (x : Coordinates k V Ω) :
    W.edgeValue e (restrict f x) =
      W.edgeValue ⟨e.val.map f, by simpa only [Finset.card_map] using e.property⟩ x := by
  let mapped : EdgeSet k V := ⟨e.val.map f, by simpa only [Finset.card_map] using e.property⟩
  have ht : KGraph.tupleEdge ((edgeEmbedding e).trans f) = mapped.val := by
    change KGraph.tupleEdge (f ∘ edgeEmbedding e) = e.val.map f
    rw [KGraph.tupleEdge_comp, tupleEdge_edgeEmbedding, Finset.map_eq_image]
  rw [edgeValue, restrict_comp]
  exact (edgeValue_eq_of_enumeration W mapped ((edgeEmbedding e).trans f) ht x).symm

/-- An embedding sends distinct source edges to distinct target edges. -/
def graphEdgeEmbedding {F : KGraph k U} {G : KGraph k V} (f : KGraph.Embedding F G) :
    F.edges ↪ G.edges where
  toFun e := ⟨e.val.image f, f.map_edge e.val e.property⟩
  inj' := by
    intro e d h
    apply Subtype.ext
    exact Finset.image_injective f.injective (congrArg Subtype.val h)

omit [Fintype U] [Fintype V] in
/-- Additional required edges can only decrease the product of `[0,1]` edge
probabilities. This statement concerns the actual common coordinate sample. -/
theorem homIntegrand_mono_embedding (W : Hypergraphon k Ω)
    {F : KGraph k U} {G : KGraph k V} (f : KGraph.Embedding F G)
    (x : Coordinates k V Ω) :
    W.homIntegrand G x ≤ W.homIntegrand F (restrict ⟨f, f.injective⟩ x) := by
  classical
  let j : F.edges ↪ G.edges := graphEdgeEmbedding f
  let B : G.edges → ℝ := fun e => W.edgeValue ⟨e.val, G.uniform e.val e.property⟩ x
  have hprod : (∏ e : G.edges, B e) ≤ ∏ e ∈ Finset.univ.map j, B e :=
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
      (fun e _ => W.nonneg _) (fun e _ _ => W.le_one _)
  rw [Finset.prod_map] at hprod
  change (∏ e : G.edges, B e) ≤ ∏ e : F.edges,
    W.edgeValue ⟨e.val, F.uniform e.val e.property⟩ (restrict ⟨f, f.injective⟩ x)
  convert hprod using 1
  apply Finset.prod_congr rfl
  intro e _
  rw [edgeValue_restrict]
  congr 1
  apply Subtype.ext
  exact Finset.map_eq_image _ _

/-- Homomorphism density is antitone under embeddings, including embeddings
whose domain or target has isolated vertices. -/
theorem homDensity_mono_embedding (W : Hypergraphon k Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : KGraph k U} {G : KGraph k V} (f : KGraph.Embedding F G) :
    W.homDensity μ G ≤ W.homDensity μ F := by
  have hi : Integrable (fun x => W.homIntegrand F (restrict ⟨f, f.injective⟩ x))
      (coordinateMeasure μ) :=
    integrable_of_range_unit
      ((W.measurable_homIntegrand F).comp (measurable_restrict _))
      (fun x => ⟨W.homIntegrand_nonneg F _, W.homIntegrand_le_one F _⟩)
  calc
    W.homDensity μ G ≤ ∫ x, W.homIntegrand F (restrict ⟨f, f.injective⟩ x) ∂coordinateMeasure μ :=
      integral_mono (W.integrable_homIntegrand G μ) hi (homIntegrand_mono_embedding W f)
    _ = W.homDensity μ F := integral_restrict μ _ (W.measurable_homIntegrand F)

end SingletonTransfer.Structure.Hypergraphon
