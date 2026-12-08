module

public import SingletonTransfer.Hypergraph.Uniform
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FunProp

/-!
# Hypergraphons with all proper-subset coordinates

Vertex coordinates have an arbitrary probability law, which may have atoms.
Every subset of size between two and `k-1` has one independent uniform
coordinate.  Restricting a global sample to two edges reuses the coordinates
of their common subsets.  Edge coins are separate independent coordinates.

The structure contains only the measurable kernel, its range, and symmetry.
No extremality, stationarity, representation, or sampling theorem is a field.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open MeasureTheory
open scoped BigOperators unitInterval ENNReal

namespace Hypergraphon

universe u v w

/-- Non-vertex proper faces of an edge. -/
abbrev AuxFace (k : ℕ) (V : Type v) := {s : Finset V // 2 ≤ s.card ∧ s.card < k}

instance auxFaceFintype (k : ℕ) (V : Type v) [Fintype V] [DecidableEq V] :
    Fintype (AuxFace k V) := inferInstanceAs (Fintype {s : Finset V // 2 ≤ s.card ∧ s.card < k})

/-- Shared global vertex and higher-face coordinates. -/
abbrev Coordinates (k : ℕ) (V : Type v) (Ω : Type u) := (V → Ω) × (AuxFace k V → I)

def mapAuxFace {k : ℕ} {U : Type w} {V : Type v} (f : U ↪ V) (s : AuxFace k U) : AuxFace k V :=
  ⟨s.val.map f, by simpa only [Finset.card_map] using s.property⟩

/-- Restriction is by an embedding of labels, and hence preserves each face size. -/
def restrict {k : ℕ} {U : Type w} {V : Type v} {Ω : Type u}
    (f : U ↪ V) (x : Coordinates k V Ω) : Coordinates k U Ω :=
  (fun i => x.1 (f i), fun s => x.2 (mapAuxFace f s))

theorem measurable_restrict {k : ℕ} {U : Type w} {V : Type v} {Ω : Type u}
    [MeasurableSpace Ω] (f : U ↪ V) : Measurable (restrict (k := k) (Ω := Ω) f) := by
  unfold restrict
  fun_prop

theorem restrict_comp {k : ℕ} {T U V Ω : Type*} (f : U ↪ V) (g : T ↪ U)
    (x : Coordinates k V Ω) : restrict g (restrict f x) = restrict (g.trans f) x := by
  apply Prod.ext
  · rfl
  · funext s
    apply congrArg x.2
    apply Subtype.ext
    exact Finset.map_map _ _ _

/-- The product law: iid vertices and independent uniform proper-face coordinates. -/
def coordinateMeasure {k : ℕ} {V : Type v} [Fintype V] [DecidableEq V]
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) : Measure (Coordinates k V Ω) :=
  (Measure.pi (fun _ : V => μ)).prod (Measure.pi (fun _ : AuxFace k V => (volume : Measure I)))

instance coordinateMeasure_probability {k : ℕ} {V : Type v} [Fintype V] [DecidableEq V]
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (coordinateMeasure (k := k) (V := V) μ) := by
  unfold coordinateMeasure
  infer_instance

end Hypergraphon

/-- A standard subset-coordinate hypergraphon over the vertex space `Ω`. -/
structure Hypergraphon (k : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  value : Hypergraphon.Coordinates k (Fin k) Ω → ℝ
  measurable_value : Measurable value
  nonneg : ∀ x, 0 ≤ value x
  le_one : ∀ x, value x ≤ 1
  symmetric : ∀ (perm : Equiv.Perm (Fin k)) x,
    value (Hypergraphon.restrict perm.toEmbedding x) = value x

namespace Hypergraphon

universe u v
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]

/-- All possible edges on a finite label set. -/
abbrev EdgeSet (k : ℕ) (V : Type v) := {e : Finset V // e.card = k}

instance edgeSetFintype : Fintype (EdgeSet k V) := inferInstanceAs (Fintype {e : Finset V // e.card = k})

/-- Choose an ordering of an edge; symmetry makes its value independent of this choice. -/
def edgeEmbedding (e : EdgeSet k V) : Fin k ↪ V :=
  ((Finset.equivFinOfCardEq e.property).symm.toEmbedding).trans (Function.Embedding.subtype _)

def edgeValue (W : Hypergraphon k Ω) (e : EdgeSet k V) (x : Coordinates k V Ω) : ℝ :=
  W.value (restrict (edgeEmbedding e) x)

omit [Fintype V] [DecidableEq V] in
@[fun_prop]
theorem measurable_edgeValue (W : Hypergraphon k Ω) (e : EdgeSet k V) :
    Measurable (W.edgeValue e) := W.measurable_value.comp (measurable_restrict _)

/-- The integrand uses a single common coordinate for each subset of labels. -/
def homIntegrand (W : Hypergraphon k Ω) (G : KGraph k V) (x : Coordinates k V Ω) : ℝ :=
  ∏ e : G.edges, W.edgeValue ⟨e.val, G.uniform e.val e.property⟩ x

omit [Fintype V] [DecidableEq V] in
@[fun_prop]
theorem measurable_homIntegrand (W : Hypergraphon k Ω) (G : KGraph k V) :
    Measurable (W.homIntegrand G) := by
  unfold homIntegrand
  fun_prop

omit [Fintype V] [DecidableEq V] in
theorem homIntegrand_nonneg (W : Hypergraphon k Ω) (G : KGraph k V) (x : Coordinates k V Ω) :
    0 ≤ W.homIntegrand G x := Finset.prod_nonneg fun _e _ => W.nonneg _

omit [Fintype V] [DecidableEq V] in
theorem homIntegrand_le_one (W : Hypergraphon k Ω) (G : KGraph k V) (x : Coordinates k V Ω) :
    W.homIntegrand G x ≤ 1 := Finset.prod_le_one₀ (fun _e _ => W.nonneg _) (fun _e _ => W.le_one _)

theorem integrable_homIntegrand (W : Hypergraphon k Ω) (G : KGraph k V)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Integrable (W.homIntegrand G) (coordinateMeasure μ) := by
  apply (integrable_const (1 : ℝ)).mono' (W.measurable_homIntegrand G).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (W.homIntegrand_nonneg G x)] using
      W.homIntegrand_le_one G x

def homDensity (W : Hypergraphon k Ω) (μ : Measure Ω) (G : KGraph k V) : ℝ :=
  ∫ x, W.homIntegrand G x ∂coordinateMeasure μ

def edgeDensity (W : Hypergraphon k Ω) (μ : Measure Ω) : ℝ :=
  ∫ x, W.value x ∂coordinateMeasure μ

theorem homDensity_nonneg (W : Hypergraphon k Ω) (μ : Measure Ω) (G : KGraph k V) :
    0 ≤ W.homDensity μ G := integral_nonneg (W.homIntegrand_nonneg G)

theorem homDensity_le_one (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : KGraph k V) : W.homDensity μ G ≤ 1 := by
  have h := integral_mono (W.integrable_homIntegrand G μ) (integrable_const (1 : ℝ))
    (W.homIntegrand_le_one G)
  simpa [homDensity] using h

/-- Fresh edge coins are distinct from every proper-face coordinate. -/
abbrev SampleSpace (k : ℕ) (V : Type v) (Ω : Type u) := Coordinates k V Ω × (EdgeSet k V → I)

def sampleMeasure (μ : Measure Ω) : Measure (SampleSpace k V Ω) :=
  (coordinateMeasure μ).prod (Measure.pi (fun _ : EdgeSet k V => (volume : Measure I)))

instance sampleMeasure_probability (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sampleMeasure (k := k) (V := V) μ) := by
  unfold sampleMeasure
  infer_instance

/-- The actual finite random hypergraph sampled from the kernel. -/
def sampleGraph (W : Hypergraphon k Ω) (x : SampleSpace k V Ω) : KGraph k V := by
  classical
  exact {
  edges := (Finset.univ.filter (fun e : EdgeSet k V => (x.2 e : ℝ) < W.edgeValue e x.1)).image Subtype.val
  uniform := by
    intro e he
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    exact e'.property }

theorem mem_sampleGraph_iff (W : Hypergraphon k Ω) (x : SampleSpace k V Ω) (e : EdgeSet k V) :
    e.val ∈ (W.sampleGraph x).edges ↔ (x.2 e : ℝ) < W.edgeValue e x.1 := by
  classical
  constructor
  · intro he
    obtain ⟨e', he', hv⟩ := Finset.mem_image.mp he
    have heq : e' = e := Subtype.ext hv
    subst e'
    exact (Finset.mem_filter.mp he').2
  · intro he
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩

end Hypergraphon
end SingletonTransfer.Structure
