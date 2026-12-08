module

public import SingletonTransfer.Structure.Hypergraphon
public import SingletonTransfer.Structure.SubsetArrayGlobalCoordinate
public import SingletonTransfer.Structure.SamplingCoordinates

/-!
# The actual uniform law of nonempty hypergraphon coordinates

Vertex, proper-face, and full-edge coordinates of a finite hypergraphon
sample form independent coordinate blocks.  Reading the appropriate block
for each actual nonempty bounded-rank face gives precisely the uniform
product on those faces.  Full faces are read first: at rank one, their
coordinates come from the edge coins and the extra vertex noise is unused.

The proof flattens the three genuine product blocks and restricts along an
explicit injection of the used coordinates.  It does not assume the desired
joint law or replace coordinate independence by a structure field.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Function
open ExchangeableArray (NonemptyFace nonemptyUniform)
open scoped unitInterval

variable {k : ℕ} {U V : Type*}

/-- The unique vertex of an actual singleton finite set. -/
def singletonVertex (s : Finset V) (hs : s.card = 1) : V :=
  Classical.choose (Finset.card_eq_one.mp hs)

theorem singletonVertex_spec (s : Finset V) (hs : s.card = 1) :
    s = {singletonVertex s hs} :=
  Classical.choose_spec (Finset.card_eq_one.mp hs)

/-- The three genuine independent coordinate blocks of a full sample. -/
abbrev SampleCoordinateIndex (k : ℕ) (V : Type*) :=
  (V ⊕ AuxFace k V) ⊕ EdgeSet k V

/-- Flatten the actual vertex, proper-face, and full-edge values. -/
def flattenSample (p : SampleSpace k V I) : SampleCoordinateIndex k V → I :=
  Sum.elim (Sum.elim p.1.1 p.1.2) p.2

theorem measurable_flattenSample : Measurable (flattenSample (k := k) (V := V)) := by
  apply Measurable.of_eval
  rintro ((v | e) | e)
  · exact (measurable_pi_apply v).comp (measurable_fst.comp measurable_fst)
  · exact (measurable_pi_apply e).comp (measurable_snd.comp measurable_fst)
  · exact (measurable_pi_apply e).comp measurable_snd

/-- The actual sample coordinate assigned to a nonempty face.  Full faces
take priority, including when the permitted rank equals one. -/
def nonemptyCoordinateIndex (e : NonemptyFace k V) : SampleCoordinateIndex k V :=
  if ht : e.val.card = k then Sum.inr ⟨e.val, ht⟩ else
  if hs : e.val.card = 1 then Sum.inl (Sum.inl (singletonVertex e.val hs)) else
    Sum.inl (Sum.inr ⟨e.val, by have he := e.property; omega⟩)

/-- The finite vertex support of a tagged sample coordinate. -/
def sampleCoordinateSupport : SampleCoordinateIndex k V → Finset V
  | Sum.inl (Sum.inl v) => {v}
  | Sum.inl (Sum.inr e) => e.val
  | Sum.inr e => e.val

theorem sampleCoordinateSupport_nonemptyCoordinateIndex (e : NonemptyFace k V) :
    sampleCoordinateSupport (nonemptyCoordinateIndex e) = e.val := by
  by_cases ht : e.val.card = k
  · simp only [nonemptyCoordinateIndex, dite_eq_left ht, sampleCoordinateSupport]
  · by_cases hs : e.val.card = 1
    · simp only [nonemptyCoordinateIndex, dite_eq_right ht, dite_eq_left hs,
        sampleCoordinateSupport]
      exact (singletonVertex_spec e.val hs).symm
    · simp only [nonemptyCoordinateIndex, dite_eq_right ht, dite_eq_right hs,
        sampleCoordinateSupport]

/-- Distinct nonempty faces use distinct coordinates of the actual sample. -/
def nonemptyCoordinateEmbedding : NonemptyFace k V ↪ SampleCoordinateIndex k V where
  toFun := nonemptyCoordinateIndex
  inj' := by
    intro e f h
    apply Subtype.ext
    have hh := congrArg sampleCoordinateSupport h
    simpa only [sampleCoordinateSupport_nonemptyCoordinateIndex] using hh

/-- Read all actual nonempty subset coordinates from the full sample. -/
def nonemptyCoordinates (p : SampleSpace k V I) : NonemptyFace k V → I :=
  fun e => flattenSample p (nonemptyCoordinateIndex e)

theorem measurable_nonemptyCoordinates :
    Measurable (nonemptyCoordinates (k := k) (V := V)) :=
  .of_eval fun e => (measurable_pi_apply (nonemptyCoordinateIndex e)).comp measurable_flattenSample

/-- A full face reads its own fresh edge coin. -/
theorem nonemptyCoordinates_of_full (p : SampleSpace k V I)
    (e : NonemptyFace k V) (ht : e.val.card = k) :
    nonemptyCoordinates p e = p.2 ⟨e.val, ht⟩ := by
  simp only [nonemptyCoordinates, nonemptyCoordinateIndex, dite_eq_left ht, flattenSample,
    Sum.elim_inr]

/-- A singleton strictly below the full rank reads the actual vertex value. -/
theorem nonemptyCoordinates_of_singleton (p : SampleSpace k V I)
    (e : NonemptyFace k V) (ht : e.val.card ≠ k) (hs : e.val.card = 1) :
    nonemptyCoordinates p e = p.1.1 (singletonVertex e.val hs) := by
  simp only [nonemptyCoordinates, nonemptyCoordinateIndex, dite_eq_right ht, dite_eq_left hs,
    flattenSample, Sum.elim_inl]

/-- Every remaining proper face reads its actual auxiliary coordinate. -/
theorem nonemptyCoordinates_of_aux (p : SampleSpace k V I)
    (e : NonemptyFace k V) (hlo : 2 ≤ e.val.card) (hhi : e.val.card < k) :
    nonemptyCoordinates p e = p.1.2 ⟨e.val, hlo, hhi⟩ := by
  have ht : e.val.card ≠ k := Nat.ne_of_lt hhi
  have hs : e.val.card ≠ 1 := by omega
  simp only [nonemptyCoordinates, nonemptyCoordinateIndex, dite_eq_right ht, dite_eq_right hs,
    flattenSample, Sum.elim_inl, Sum.elim_inr]

section FiniteLaw

variable [Fintype V] [DecidableEq V]

/-- Flattening the three actual independent blocks preserves their full
finite product law. -/
theorem measurePreserving_flattenSample :
    MeasurePreserving (flattenSample (k := k) (V := V))
      (sampleMeasure (volume : Measure I))
      (Measure.pi (fun _ : SampleCoordinateIndex k V => (volume : Measure I))) := by
  have h₀ := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : V ⊕ AuxFace k V => (volume : Measure I))
  have h₁ := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : SampleCoordinateIndex k V => (volume : Measure I))
  exact h₁.comp (h₀.prod (MeasurePreserving.id
    (Measure.pi (fun _ : EdgeSet k V => (volume : Measure I)))))

/-- The real hypergraphon sample gives precisely the genuine independent
uniform law on all nonempty faces, for every rank including zero and one. -/
theorem measurePreserving_nonemptyCoordinates :
    MeasurePreserving (nonemptyCoordinates (k := k) (V := V))
      (sampleMeasure (volume : Measure I)) (nonemptyUniform k V) := by
  have h := (Sampling.measurePreserving_coordinateRestriction
    (fun _ : SampleCoordinateIndex k V => (volume : Measure I))
    nonemptyCoordinateEmbedding).comp (measurePreserving_flattenSample (k := k) (V := V))
  change MeasurePreserving (nonemptyCoordinates (k := k) (V := V))
    (sampleMeasure (volume : Measure I))
    (Measure.pi (fun _ : NonemptyFace k V => (volume : Measure I))) at h
  simpa only [nonemptyUniform, Measure.infinitePi_eq_pi] using h

/-- Exact push-forward identity for the actual nonempty coordinates. -/
theorem nonemptyCoordinates_map :
    (sampleMeasure (k := k) (V := V) (volume : Measure I)).map nonemptyCoordinates =
      nonemptyUniform k V :=
  measurePreserving_nonemptyCoordinates.map_eq

end FiniteLaw

end SingletonTransfer.Structure.Hypergraphon
