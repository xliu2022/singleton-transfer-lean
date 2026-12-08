module

public import SingletonTransfer.Structure.ExchangeableArrayIndices
public import SingletonTransfer.Hypergraph.Uniform
public import SingletonTransfer.Structure.SamplingCoordinates
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Actual symmetric subset-coordinate array generators

A model consists only of one measurable, permutation-invariant function at
each rank.  Each function reads all subset coordinates, including the empty
and full faces.  Sampling evaluates these functions on the coordinates of
each actual finite face.  The chosen enumeration of a face has no effect,
and sampling commutes with every injective vertex relabeling.

Finite and arbitrary-vertex sample laws are genuine push-forwards of
`Measure.pi` and `Measure.infinitePi`, respectively.  No matching law,
conditional independence, or representation assertion is a structure field.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory Set
open scoped unitInterval

universe u v w z

/-- A concrete family of symmetric measurable functions of independent
subset coordinates.  The rank-zero input includes the empty-face coordinate. -/
structure SubsetArrayModel (k : ℕ) (C : Type u) [MeasurableSpace C] where
  value : (r : ℕ) → r ≤ k → Array r (Fin r) I → C
  measurable_value : ∀ r hr, Measurable (value r hr)
  symmetric : ∀ r hr (p : Equiv.Perm (Fin r)) (u : Array r (Fin r) I),
    value r hr (relabel p.toEmbedding u) = value r hr u

namespace SubsetArrayModel

variable {k r : ℕ} {U : Type u} {V : Type v} {W : Type w} {C : Type z}

/-- Inclusion of the actual face indices when the permitted rank is enlarged. -/
def raiseFace (hr : r ≤ k) : Face r V ↪ Face k V where
  toFun e := ⟨e.val, e.property.trans hr⟩
  inj' := by
    intro e d h
    apply Subtype.ext
    exact congrArg (fun a : Face k V => a.val) h

@[simp] theorem raiseFace_val (hr : r ≤ k) (e : Face r V) :
    (raiseFace hr e).val = e.val := rfl

/-- Reading the coordinates on an embedded finite vertex set, keeping all
faces up to the selected rank. -/
def coordinatesAlong [DecidableEq V] (hr : r ≤ k) (f : U ↪ V)
    (u : Array k V I) : Array r U I :=
  fun e => u (mapFace f (raiseFace hr e))

theorem measurable_coordinatesAlong [DecidableEq V] (hr : r ≤ k) (f : U ↪ V) :
    Measurable (coordinatesAlong hr f) :=
  .of_eval fun _ => measurable_pi_apply _

/-- Restricting the original array and then reading a face is composition
of the actual vertex embeddings. -/
theorem coordinatesAlong_relabel [DecidableEq V] [DecidableEq W]
    (hr : r ≤ k) (f : U ↪ V) (g : V ↪ W) (u : Array k W I) :
    coordinatesAlong hr f (relabel g u) = coordinatesAlong hr (f.trans g) u := by
  funext e
  simp only [coordinatesAlong, relabel_apply, mapFace_comp]

/-- A change of the vertex ordering pulls back precisely the local subset
coordinates by the same change of ordering. -/
theorem coordinatesAlong_comp [DecidableEq U] [DecidableEq V]
    (hr : r ≤ k) (f : W ↪ U) (g : U ↪ V) (u : Array k V I) :
    coordinatesAlong hr (f.trans g) u = relabel f (coordinatesAlong hr g u) := by
  funext e
  apply congrArg u
  apply Subtype.ext
  simp only [mapFace_val, raiseFace_val, Finset.image_image]
  rfl

/-- One chosen bijective enumeration of the finite vertices of a face. -/
def enumeration (e : Face k V) : Fin e.val.card ↪ V :=
  (Finset.equivFinOfCardEq rfl).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ e.val))

theorem enumeration_image [DecidableEq V] (e : Face k V) :
    KGraph.tupleEdge (enumeration e) = e.val :=
  KGraph.tupleEdge_equiv e.val (Finset.equivFinOfCardEq rfl).symm

/-- The actual generated array on any vertex type.  Only the evaluated
face is finite; the full vertex type need not be finite or countable. -/
def sample [DecidableEq V] [MeasurableSpace C] (M : SubsetArrayModel k C)
    (u : Array k V I) : Array k V C :=
  fun e => M.value e.val.card e.property
    (coordinatesAlong e.property (enumeration e) u)

theorem measurable_sample [DecidableEq V] [MeasurableSpace C]
    (M : SubsetArrayModel k C) : Measurable (M.sample (V := V)) := by
  apply measurable_pi_iff.mpr
  intro e
  exact (M.measurable_value e.val.card e.property).comp
    (measurable_coordinatesAlong e.property (enumeration e))

/-- The evaluation on a face agrees with any injective enumeration of that
face; in particular, it is independent of the chosen ordering. -/
theorem sample_apply_of_enumeration [DecidableEq V] [MeasurableSpace C]
    (M : SubsetArrayModel k C) (u : Array k V I) (e : Face k V)
    (hr : r ≤ k) (f : Fin r ↪ V) (hf : KGraph.tupleEdge f = e.val) :
    M.sample u e = M.value r hr (coordinatesAlong hr f u) := by
  have her : e.val.card = r := by
    rw [← hf]
    exact KGraph.tupleEdge_card f f.injective
  subst r
  obtain ⟨p, hp⟩ := KGraph.exists_perm_of_tupleEdge_eq (enumeration e).injective
    ((enumeration_image e).trans hf.symm)
  have hcomp : p.toEmbedding.trans (enumeration e) = f := by
    ext i
    exact congrFun hp i
  change M.value e.val.card hr (coordinatesAlong hr (enumeration e) u) = _
  calc
    _ = M.value e.val.card hr
        (relabel p.toEmbedding (coordinatesAlong hr (enumeration e) u)) :=
      (M.symmetric e.val.card hr p _).symm
    _ = M.value e.val.card hr (coordinatesAlong hr f u) := by
      rw [← coordinatesAlong_comp, hcomp]

/-- Sampling is natural under every actual vertex embedding, including
embeddings between infinite vertex sets. -/
theorem sample_relabel [DecidableEq U] [DecidableEq V] [MeasurableSpace C]
    (M : SubsetArrayModel k C) (f : U ↪ V) (u : Array k V I) :
    M.sample (relabel f u) = relabel f (M.sample u) := by
  funext e
  have himage : KGraph.tupleEdge ((enumeration e).trans f) = (mapFace f e).val := by
    change KGraph.tupleEdge (f ∘ enumeration e) = e.val.image f
    rw [KGraph.tupleEdge_comp, enumeration_image]
  rw [relabel_apply, M.sample_apply_of_enumeration u (mapFace f e)
    e.property ((enumeration e).trans f) himage]
  exact congrArg (M.value e.val.card e.property)
    (coordinatesAlong_relabel e.property (enumeration e) f u)

section Laws

variable [DecidableEq V] [MeasurableSpace C]

/-- The actual finite-vertex sample law, with one independent uniform
coordinate for every face, including the empty face. -/
def finiteSampleLaw (M : SubsetArrayModel k C) (V : Type v)
    [Fintype V] [DecidableEq V] : Measure (Array k V C) :=
  (Measure.pi (fun _ : Face k V => (volume : Measure I))).map M.sample

instance finiteSampleLaw_probability (M : SubsetArrayModel k C)
    [Fintype V] : IsProbabilityMeasure (M.finiteSampleLaw V) := by
  unfold finiteSampleLaw
  infer_instance

/-- The actual sample law on an arbitrary vertex set, obtained from the
genuine infinite product of the independent uniform face coordinates. -/
def infiniteSampleLaw (M : SubsetArrayModel k C) (V : Type v)
    [DecidableEq V] : Measure (Array k V C) :=
  (Measure.infinitePi (fun _ : Face k V => (volume : Measure I))).map M.sample

instance infiniteSampleLaw_probability (M : SubsetArrayModel k C) :
    IsProbabilityMeasure (M.infiniteSampleLaw V) := by
  unfold infiniteSampleLaw
  infer_instance

/-- On a finite vertex set the finite and infinite product constructions
give exactly the same sample law. -/
theorem infiniteSampleLaw_eq_finiteSampleLaw (M : SubsetArrayModel k C)
    [Fintype V] : M.infiniteSampleLaw V = M.finiteSampleLaw V := by
  rw [infiniteSampleLaw, finiteSampleLaw, Measure.infinitePi_eq_pi]

/-- Injective restriction of independent finite face coordinates preserves
their actual product probability law. -/
theorem measurePreserving_finite_relabel [Fintype U] [DecidableEq U] [Fintype V]
    (f : U ↪ V) :
    MeasurePreserving (relabel (k := k) (C := I) f)
      (Measure.pi (fun _ : Face k V => (volume : Measure I)))
      (Measure.pi (fun _ : Face k U => (volume : Measure I))) :=
  Sampling.measurePreserving_coordinateRestriction
    (fun _ : Face k V => (volume : Measure I)) (mapFace f)

/-- The actual finite sample laws are compatible with every injective
restriction of their vertex sets. -/
theorem finiteSampleLaw_map_relabel (M : SubsetArrayModel k C)
    [Fintype U] [DecidableEq U] [Fintype V] (f : U ↪ V) :
    (M.finiteSampleLaw V).map (relabel f) = M.finiteSampleLaw U := by
  have hcomp : relabel f ∘ M.sample = M.sample ∘ relabel (C := I) f := by
    funext u
    exact (M.sample_relabel f u).symm
  rw [finiteSampleLaw, Measure.map_map (measurable_relabel f) M.measurable_sample,
    hcomp, ← Measure.map_map M.measurable_sample (measurable_relabel f),
    (measurePreserving_finite_relabel f).map_eq]
  rfl

/-- The genuine infinite uniform product is preserved by reading any
injectively selected family of face coordinates. -/
theorem measurePreserving_infinite_relabel [DecidableEq U] (f : U ↪ V) :
    MeasurePreserving (relabel (k := k) (C := I) f)
      (Measure.infinitePi (fun _ : Face k V => (volume : Measure I)))
      (Measure.infinitePi (fun _ : Face k U => (volume : Measure I))) where
  measurable := measurable_relabel f
  map_eq := Measure.map_infinitePi_infinitePi_of_inj (mapFace f).injective

/-- The actual generated laws are compatible under arbitrary injective
vertex restrictions, without finiteness assumptions on either vertex set. -/
theorem infiniteSampleLaw_map_relabel (M : SubsetArrayModel k C)
    [DecidableEq U] (f : U ↪ V) :
    (M.infiniteSampleLaw V).map (relabel f) = M.infiniteSampleLaw U := by
  have hcomp : relabel f ∘ M.sample = M.sample ∘ relabel (C := I) f := by
    funext u
    exact (M.sample_relabel f u).symm
  rw [infiniteSampleLaw, Measure.map_map (measurable_relabel f) M.measurable_sample,
    hcomp, ← Measure.map_map M.measurable_sample (measurable_relabel f),
    (measurePreserving_infinite_relabel f).map_eq]
  rfl

/-- Each finite vertex marginal of the infinite sample is exactly the
sample from the finite independent uniform coordinate law. -/
theorem infiniteSampleLaw_map_finite_relabel (M : SubsetArrayModel k C)
    [Fintype U] [DecidableEq U] (f : U ↪ V) :
    (M.infiniteSampleLaw V).map (relabel f) = M.finiteSampleLaw U := by
  rw [M.infiniteSampleLaw_map_relabel f, M.infiniteSampleLaw_eq_finiteSampleLaw]

/-- Every concrete model yields an exchangeable finite array law. -/
theorem finiteSampleLaw_exchangeable (M : SubsetArrayModel k C) [Fintype V] :
    IsExchangeable (M.finiteSampleLaw V) :=
  fun p => M.finiteSampleLaw_map_relabel p.toEmbedding

/-- Every concrete model yields an exchangeable array law on an arbitrary
vertex set, using the actual infinite product construction. -/
theorem infiniteSampleLaw_exchangeable (M : SubsetArrayModel k C) :
    IsExchangeable (M.infiniteSampleLaw V) :=
  fun p => M.infiniteSampleLaw_map_relabel p.toEmbedding

end Laws

section MapColors

variable [MeasurableSpace C] {D : Type*} [MeasurableSpace D]

/-- Applying a measurable map to the output colors gives another concrete
subset-coordinate model. -/
def map (M : SubsetArrayModel k C) (g : C → D) (hg : Measurable g) :
    SubsetArrayModel k D where
  value r hr := g ∘ M.value r hr
  measurable_value r hr := hg.comp (M.measurable_value r hr)
  symmetric r hr p u := congrArg g (M.symmetric r hr p u)

/-- Color maps commute pointwise with actual sampling. -/
theorem map_sample [DecidableEq V] (M : SubsetArrayModel k C)
    (g : C → D) (hg : Measurable g) (u : Array k V I) :
    (M.map g hg).sample u = fun e => g (M.sample u e) := rfl

/-- The finite law of mapped colors is the exact push-forward of the
original generated array law. -/
theorem map_finiteSampleLaw [Fintype V] [DecidableEq V]
    (M : SubsetArrayModel k C) (g : C → D) (hg : Measurable g) :
    (M.map g hg).finiteSampleLaw V =
      (M.finiteSampleLaw V).map (fun x e => g (x e)) := by
  have hm : Measurable (fun x : Array k V C => fun e => g (x e)) :=
    .of_eval fun e => hg.comp (measurable_pi_apply e)
  rw [finiteSampleLaw, finiteSampleLaw,
    Measure.map_map hm M.measurable_sample]
  rfl

/-- The same exact output-color push-forward formula for arbitrary vertex
sets with the infinite product source. -/
theorem map_infiniteSampleLaw [DecidableEq V]
    (M : SubsetArrayModel k C) (g : C → D) (hg : Measurable g) :
    (M.map g hg).infiniteSampleLaw V =
      (M.infiniteSampleLaw V).map (fun x e => g (x e)) := by
  have hm : Measurable (fun x : Array k V C => fun e => g (x e)) :=
    .of_eval fun e => hg.comp (measurable_pi_apply e)
  rw [infiniteSampleLaw, infiniteSampleLaw,
    Measure.map_map hm M.measurable_sample]
  rfl

end MapColors

end SubsetArrayModel

end SingletonTransfer.Structure.ExchangeableArray
