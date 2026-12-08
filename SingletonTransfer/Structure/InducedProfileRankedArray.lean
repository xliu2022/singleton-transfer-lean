module

public import SingletonTransfer.Structure.InducedProfileExchangeability
public import SingletonTransfer.Structure.ExchangeableArrayIndices

/-!
# The actual ranked array associated to a uniform random graph

The genuine infinite graph law of a finite-limit profile is pushed forward
to the array indexed by all faces of rank at most k. Coordinates of rank k
retain the original edge indicators, and all lower coordinates are false.
The construction commutes with every vertex embedding. Its law is a genuine
exchangeable probability measure, and its entire top-rank marginal is exactly
the original infinite graph law.

This is a change of coordinates, not a representation theorem.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.InducedProfile

open MeasureTheory
attribute [local instance] Classical.propDecidable

variable {k : ℕ}

/-- An unordered uniform edge is an actual face in the ranked index set. -/
def uniformFace : EdgeIndex k ↪ ExchangeableArray.Face k ℕ where
  toFun e := ⟨e.val, e.property.le⟩
  inj' := by
    intro e f h
    apply Subtype.ext
    exact congrArg (fun a : ExchangeableArray.Face k ℕ => a.val) h

@[simp] theorem uniformFace_val (e : EdgeIndex k) :
    (uniformFace e).val = e.val := rfl

@[simp] theorem uniformFace_card (e : EdgeIndex k) :
    (uniformFace e).val.card = k := e.property

theorem uniformFace_map (g : ℕ ↪ ℕ) (e : EdgeIndex k) :
    uniformFace (edgeMap g e) = ExchangeableArray.mapFace g (uniformFace e) := by
  apply Subtype.ext
  rfl

/-- Add the lower ranks as deterministic false coordinates. -/
def liftUniformArray (x : EdgeIndex k → Bool) : ExchangeableArray.Array k ℕ Bool :=
  fun f => if h : f.val.card = k then x ⟨f.val, h⟩ else false

/-- Read the entire uniform rank, with no loss or reordering of edges. -/
def readUniformArray (x : ExchangeableArray.Array k ℕ Bool) : EdgeIndex k → Bool :=
  fun e => x (uniformFace e)

@[simp] theorem liftUniformArray_uniformFace (x : EdgeIndex k → Bool) (e : EdgeIndex k) :
    liftUniformArray x (uniformFace e) = x e := by
  change (if h : e.val.card = k then x ⟨e.val, h⟩ else false) = x e
  simp only [e.property, dite_true]

theorem liftUniformArray_lower (x : EdgeIndex k → Bool)
    (f : ExchangeableArray.Face k ℕ) (hf : f.val.card < k) :
    liftUniformArray x f = false := by
  simp only [liftUniformArray, Nat.ne_of_lt hf, dite_false]

@[simp] theorem readUniformArray_liftUniformArray (x : EdgeIndex k → Bool) :
    readUniformArray (liftUniformArray x) = x := by
  funext e
  exact liftUniformArray_uniformFace x e

theorem liftUniformArray_injective : Function.Injective (liftUniformArray (k := k)) :=
  Function.LeftInverse.injective readUniformArray_liftUniformArray

theorem measurable_liftUniformArray : Measurable (liftUniformArray (k := k)) := by
  apply Measurable.of_eval
  intro f
  by_cases hf : f.val.card = k
  · simpa only [liftUniformArray, hf, dite_true] using
      (measurable_pi_apply (⟨f.val, hf⟩ : EdgeIndex k))
  · simpa only [liftUniformArray, hf, dite_false] using
      (measurable_const : Measurable (fun _ : EdgeIndex k → Bool => false))

theorem measurable_readUniformArray : Measurable (readUniformArray (k := k)) :=
  .of_eval fun e => measurable_pi_apply (uniformFace e)

/-- The actual lift commutes with all injective vertex relabelings. -/
theorem liftUniformArray_relabel (g : ℕ ↪ ℕ) (x : EdgeIndex k → Bool) :
    liftUniformArray (fun e => x (edgeMap g e)) =
      ExchangeableArray.relabel g (liftUniformArray x) := by
  funext f
  by_cases hf : f.val.card = k
  · have hgf : (ExchangeableArray.mapFace g f).val.card = k := by
      rw [ExchangeableArray.mapFace_card]
      exact hf
    simp only [ExchangeableArray.relabel_apply, liftUniformArray, hf, hgf, dite_true]
    rfl
  · have hgf : (ExchangeableArray.mapFace g f).val.card ≠ k := by
      rw [ExchangeableArray.mapFace_card]
      exact hf
    simp only [ExchangeableArray.relabel_apply, liftUniformArray, hf, hgf, dite_false]

theorem readUniformArray_relabel (g : ℕ ↪ ℕ)
    (x : ExchangeableArray.Array k ℕ Bool) :
    readUniformArray (ExchangeableArray.relabel g x) =
      fun e => readUniformArray x (edgeMap g e) := by
  funext e
  simp only [readUniformArray, ExchangeableArray.relabel_apply, uniformFace_map]

/-- The actual ranked probability law obtained from the genuine infinite graph. -/
def rankedGraphLaw (p : HomProfile k) (hp : p ∈ limitProfiles k) :
    Measure (ExchangeableArray.Array k ℕ Bool) :=
  (infiniteGraphLaw p hp).map liftUniformArray

instance rankedGraphLaw_probability (p : HomProfile k) (hp : p ∈ limitProfiles k) :
    IsProbabilityMeasure (rankedGraphLaw p hp) := by
  unfold rankedGraphLaw
  infer_instance

/-- The complete ranked law is invariant even under arbitrary vertex embeddings. -/
theorem rankedGraphLaw_reindex (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (g : ℕ ↪ ℕ) :
    (rankedGraphLaw p hp).map (ExchangeableArray.relabel g) = rankedGraphLaw p hp := by
  unfold rankedGraphLaw
  rw [Measure.map_map (ExchangeableArray.measurable_relabel g) measurable_liftUniformArray]
  have hcomp : ExchangeableArray.relabel g ∘ liftUniformArray (k := k) =
      liftUniformArray ∘ (fun x e => x (edgeMap g e)) := by
    funext x
    exact (liftUniformArray_relabel g x).symm
  rw [hcomp, ← Measure.map_map measurable_liftUniformArray
    (Measurable.of_eval fun e => measurable_pi_apply (edgeMap g e)),
    infiniteGraphLaw_reindex p hp g]

theorem rankedGraphLaw_exchangeable (p : HomProfile k) (hp : p ∈ limitProfiles k) :
    ExchangeableArray.IsExchangeable (rankedGraphLaw p hp) :=
  fun g => rankedGraphLaw_reindex p hp g.toEmbedding

/-- The whole uniform-array marginal, not only individual edge laws, is recovered. -/
theorem rankedGraphLaw_readUniformArray (p : HomProfile k) (hp : p ∈ limitProfiles k) :
    (rankedGraphLaw p hp).map readUniformArray = infiniteGraphLaw p hp := by
  unfold rankedGraphLaw
  rw [Measure.map_map measurable_readUniformArray measurable_liftUniformArray]
  have hcomp : readUniformArray ∘ liftUniformArray = (id : (EdgeIndex k → Bool) → _) := by
    funext x
    exact readUniformArray_liftUniformArray x
  rw [hcomp, Measure.map_id]

/-- In particular every top-rank coordinate has its original graph-law distribution. -/
theorem rankedGraphLaw_uniformFace (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (e : EdgeIndex k) :
    (rankedGraphLaw p hp).map (fun x => x (uniformFace e)) =
      (infiniteGraphLaw p hp).map (fun x => x e) := by
  rw [← rankedGraphLaw_readUniformArray p hp,
    Measure.map_map (measurable_pi_apply e) measurable_readUniformArray]
  rfl

end SingletonTransfer.Structure.InducedProfile
