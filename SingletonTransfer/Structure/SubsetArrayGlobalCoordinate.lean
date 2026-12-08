module

public import SingletonTransfer.Structure.SubsetArrayModel
public import SingletonTransfer.Structure.InfiniteProductSplit

/-!
# Separating the genuine global subset coordinate

The empty face supplies one global uniform coordinate. All nonempty faces
supply a separate genuine product of independent uniforms. This file gives
the exact measurable splitting and its product-law identity, together with
the naturality of sampling after the empty coordinate is fixed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory ProbabilityTheory
open scoped unitInterval

universe u v w
variable {k : ℕ} {U : Type u} {V : Type v} {C : Type w}

/-- Bounded-rank faces with the global empty face removed. -/
abbrev NonemptyFace (k : ℕ) (V : Type*) :=
  {e : Finset V // 0 < e.card ∧ e.card ≤ k}

/-- The actual empty face at any permitted rank. -/
def emptyFace (k : ℕ) (V : Type*) : Face k V := ⟨∅, by simp⟩

/-- Inclusion of actual nonempty faces into all bounded-rank faces. -/
def nonemptyFaceEmbedding : NonemptyFace k V ↪ Face k V where
  toFun e := ⟨e.val, e.property.2⟩
  inj' := by
    intro e f h
    apply Subtype.ext
    exact congrArg (fun a : Face k V => a.val) h

/-- Read the complete nonempty-face block. -/
def nonemptyCoordinates (x : Array k V C) : NonemptyFace k V → C :=
  fun e => x (nonemptyFaceEmbedding e)

/-- Insert a specified global coordinate into actual nonempty coordinates. -/
def addEmpty (a : C) (u : NonemptyFace k V → C) : Array k V C :=
  fun e => if h : 0 < e.val.card then u ⟨e.val, h, e.property⟩ else a

/-- The actual empty/nonempty split. -/
def emptySplit (x : Array k V C) : C × (NonemptyFace k V → C) :=
  (x (emptyFace k V), nonemptyCoordinates x)

theorem measurable_nonemptyCoordinates [MeasurableSpace C] :
    Measurable (nonemptyCoordinates (k := k) (V := V) (C := C)) :=
  .of_eval fun _ => measurable_pi_apply _

theorem measurable_addEmpty [MeasurableSpace C] :
    Measurable (Function.uncurry (addEmpty (k := k) (V := V) (C := C))) := by
  apply Measurable.of_eval
  intro e
  change Measurable (fun p : C × (NonemptyFace k V → C) => addEmpty p.1 p.2 e)
  by_cases h : 0 < e.val.card
  · simpa only [addEmpty, dite_eq_left h,
      Function.comp_def] using
      (measurable_pi_apply (⟨e.val, h, e.property⟩ : NonemptyFace k V)).comp
        (measurable_snd : Measurable (Prod.snd :
          C × (NonemptyFace k V → C) → (NonemptyFace k V → C)))
  · simpa only [addEmpty, dite_eq_right h] using
      (measurable_fst : Measurable (Prod.fst : C × (NonemptyFace k V → C) → C))

theorem measurable_emptySplit [MeasurableSpace C] :
    Measurable (emptySplit (k := k) (V := V) (C := C)) :=
  (measurable_pi_apply _).prodMk measurable_nonemptyCoordinates

@[simp] theorem addEmpty_emptyFace (a : C) (u : NonemptyFace k V → C) :
    addEmpty a u (emptyFace k V) = a := by
  exact dite_eq_right (Nat.lt_irrefl 0)

@[simp] theorem addEmpty_nonemptyFace (a : C) (u : NonemptyFace k V → C)
    (e : NonemptyFace k V) : addEmpty a u (nonemptyFaceEmbedding e) = u e := by
  change (if h : 0 < e.val.card then u ⟨e.val, h, e.property.2⟩ else a) = u e
  rw [dite_eq_left e.property.1]

@[simp] theorem nonemptyCoordinates_addEmpty (a : C) (u : NonemptyFace k V → C) :
    nonemptyCoordinates (addEmpty a u) = u := by
  funext e
  exact addEmpty_nonemptyFace a u e

@[simp] theorem addEmpty_emptySplit (x : Array k V C) :
    addEmpty (emptySplit x).1 (emptySplit x).2 = x := by
  funext e
  unfold addEmpty
  split
  · rfl
  · rename_i h
    have he : e = emptyFace k V := by
      apply Subtype.ext
      exact Finset.card_eq_zero.mp (by omega)
    subst e
    rfl

@[simp] theorem emptySplit_addEmpty (a : C) (u : NonemptyFace k V → C) :
    emptySplit (addEmpty a u) = (a, u) := by
  simp only [emptySplit, addEmpty_emptyFace, nonemptyCoordinates_addEmpty]

/-- Exact measurable splitting of the global coordinate from all other faces. -/
def emptySplitEquiv [MeasurableSpace C] :
    Array k V C ≃ᵐ C × (NonemptyFace k V → C) where
  toFun := emptySplit
  invFun := Function.uncurry addEmpty
  left_inv := addEmpty_emptySplit
  right_inv p := emptySplit_addEmpty p.1 p.2
  measurable_toFun := measurable_emptySplit
  measurable_invFun := measurable_addEmpty

/-- The genuine uniform product on all nonempty faces. -/
def nonemptyUniform (k : ℕ) (V : Type*) : Measure (NonemptyFace k V → I) :=
  Measure.infinitePi (fun _ : NonemptyFace k V => (volume : Measure I))

instance nonemptyUniform_probability : IsProbabilityMeasure (nonemptyUniform k V) := by
  unfold nonemptyUniform
  infer_instance

/-- The actual global uniform coordinate is independent of the entire
nonempty-coordinate array. -/
theorem uniform_empty_nonempty_indep :
    IndepFun (fun x : Array k V I => x (emptyFace k V)) nonemptyCoordinates
      (Measure.infinitePi (fun _ : Face k V => (volume : Measure I))) := by
  let e0 : Unit ↪ Face k V := ⟨fun _ => emptyFace k V, fun _ _ _ => Subsingleton.elim _ _⟩
  have hd : Disjoint (Set.range e0) (Set.range (nonemptyFaceEmbedding (k := k) (V := V))) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_, rfl⟩ ⟨e, he⟩
    have hv : e.val = ∅ := congrArg (fun a : Face k V => a.val) he
    have hpos := e.property.1
    rw [hv, Finset.card_empty] at hpos
    omega
  have hi := infinitePi_indep_embedding_blocks
    (fun _ : Face k V => (volume : Measure I)) e0 nonemptyFaceEmbedding hd
  exact hi.comp (measurable_pi_apply ()) measurable_id

/-- Splitting the true uniform source gives exactly one uniform coordinate
and an independent uniform product over all nonempty faces. -/
theorem uniform_emptySplit_map :
    (Measure.infinitePi (fun _ : Face k V => (volume : Measure I))).map emptySplit =
      (volume : Measure I).prod (nonemptyUniform k V) := by
  have hm := (uniform_empty_nonempty_indep (k := k) (V := V)).map_prod_eq_prod_map_map
    (measurable_pi_apply _).aemeasurable measurable_nonemptyCoordinates.aemeasurable
  change _ = _ at hm
  rw [Measure.infinitePi_map_eval] at hm
  have hn : (Measure.infinitePi (fun _ : Face k V => (volume : Measure I))).map
      nonemptyCoordinates = nonemptyUniform k V :=
    Measure.map_infinitePi_infinitePi_of_inj nonemptyFaceEmbedding.injective
  exact hm.trans (congrArg ((volume : Measure I).prod) hn)

/-- The splitting map preserves the complete actual probability law. -/
theorem measurePreserving_uniform_emptySplit :
    MeasurePreserving (emptySplit (k := k) (V := V) (C := I))
      (Measure.infinitePi (fun _ : Face k V => (volume : Measure I)))
      ((volume : Measure I).prod (nonemptyUniform k V)) :=
  ⟨measurable_emptySplit, uniform_emptySplit_map⟩

/-- Actual vertex embeddings preserve nonempty face sizes. -/
def mapNonemptyFace [DecidableEq V] (f : U ↪ V) : NonemptyFace k U ↪ NonemptyFace k V where
  toFun e := ⟨e.val.image f, by
    simpa only [Finset.card_image_of_injective _ f.injective] using e.property⟩
  inj' := by
    intro e d h
    apply Subtype.ext
    exact Finset.image_injective f.injective
      (congrArg (fun a : NonemptyFace k V => a.val) h)

/-- Restriction of the actual nonempty subset coordinates. -/
def nonemptyRelabel [DecidableEq V] (f : U ↪ V) (x : NonemptyFace k V → C) :
    NonemptyFace k U → C := fun e => x (mapNonemptyFace f e)

theorem measurable_nonemptyRelabel [DecidableEq V] [MeasurableSpace C] (f : U ↪ V) :
    Measurable (nonemptyRelabel (k := k) (C := C) f) :=
  .of_eval fun _ => measurable_pi_apply _

/-- Fixing the one global coordinate commutes pointwise with every
restriction of the vertex set. -/
theorem relabel_addEmpty [DecidableEq V] (f : U ↪ V) (a : C)
    (u : NonemptyFace k V → C) :
    relabel f (addEmpty a u) = addEmpty a (nonemptyRelabel f u) := by
  funext e
  change addEmpty a u (mapFace f e) = _
  by_cases h : 0 < e.val.card
  · have hf : 0 < (mapFace f e).val.card := by rwa [mapFace_card]
    simp only [addEmpty, dite_eq_left hf, dite_eq_left h, nonemptyRelabel]
    rfl
  · have hf : ¬0 < (mapFace f e).val.card := by rwa [mapFace_card]
    simp only [addEmpty, dite_eq_right hf, dite_eq_right h]

namespace SubsetArrayModel

variable [MeasurableSpace C] [DecidableEq V]

/-- The actual sample with the empty-face coordinate fixed to a specified value. -/
def frozenSample (M : SubsetArrayModel k C) (a : I) (u : NonemptyFace k V → I) :
    Array k V C := M.sample (addEmpty a u)

theorem measurable_frozenSample (M : SubsetArrayModel k C) :
    Measurable (Function.uncurry (M.frozenSample (V := V))) :=
  M.measurable_sample.comp measurable_addEmpty

theorem measurable_frozenSample_section (M : SubsetArrayModel k C) (a : I) :
    Measurable (M.frozenSample (V := V) a) :=
  M.measurable_frozenSample.of_uncurry_left

theorem frozenSample_relabel [DecidableEq U] (M : SubsetArrayModel k C)
    (f : U ↪ V) (a : I) (u : NonemptyFace k V → I) :
    M.frozenSample a (nonemptyRelabel f u) = relabel f (M.frozenSample a u) := by
  unfold frozenSample
  rw [← relabel_addEmpty, M.sample_relabel]

/-- The actual probability law after freezing the global coordinate. -/
def frozenSampleLaw (M : SubsetArrayModel k C) (a : I) (V : Type*) [DecidableEq V] :
    Measure (Array k V C) := (nonemptyUniform k V).map (M.frozenSample a)

instance frozenSampleLaw_probability (M : SubsetArrayModel k C) (a : I) :
    IsProbabilityMeasure (M.frozenSampleLaw a V) := by
  unfold frozenSampleLaw
  infer_instance

/-- The actual model law is precisely the mixture of its frozen samples
over one independent global uniform coordinate. -/
theorem infiniteSampleLaw_eq_global_mixture (M : SubsetArrayModel k C) :
    M.infiniteSampleLaw V =
      ((volume : Measure I).prod (nonemptyUniform k V)).map
        (Function.uncurry M.frozenSample) := by
  rw [← uniform_emptySplit_map,
    Measure.map_map M.measurable_frozenSample measurable_emptySplit]
  apply congrArg (Measure.map · _)
  funext u
  exact (congrArg M.sample (addEmpty_emptySplit u)).symm

end SubsetArrayModel

end SingletonTransfer.Structure.ExchangeableArray
