module

public import SingletonTransfer.Structure.SubsetArrayModel
public import SingletonTransfer.Structure.UniformArrayCoordinates

/-!
# An actual rank lift of a subset-coordinate model

A lower-rank model generates the proper-face colors.  One jointly measurable
sampler reads those colors and a fresh full-face coordinate.  Its pointwise
permutation invariance gives an actual symmetric model at the next rank.

The lower-rank values are a measurable color map of the original model.
All formulas below concern the actual functions and arrays; no prescribed
law, conditional-independence assertion, or representation hypothesis is
part of the construction.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.ExchangeableArray.SubsetArrayModel

open MeasureTheory Function
open scoped unitInterval

universe u v w z

variable {k r : ℕ} {U : Type u} {V : Type v} {C : Type w} {D : Type z}

/-- Restrict an actual array to the faces of smaller rank. -/
def lowerCoordinates (x : Array (k + 1) V C) : Array k V C :=
  fun e => x (raiseFace (Nat.le_succ k) e)

@[simp] theorem lowerCoordinates_apply (x : Array (k + 1) V C) (e : Face k V) :
    lowerCoordinates x e = x (raiseFace (Nat.le_succ k) e) := rfl

theorem measurable_lowerCoordinates [MeasurableSpace C] :
    Measurable (lowerCoordinates (k := k) (V := V) (C := C)) :=
  .of_eval fun _ => measurable_pi_apply _

/-- Restricting rank and restricting vertices commute pointwise. -/
theorem lowerCoordinates_relabel [DecidableEq V] (f : U ↪ V)
    (x : Array (k + 1) V C) :
    lowerCoordinates (relabel f x) = relabel f (lowerCoordinates x) := rfl

/-- The full coordinate of the standard finite vertex set. -/
def fullFace (r : ℕ) : Face r (Fin r) :=
  ⟨Finset.univ, by simp⟩

@[simp] theorem fullFace_val (r : ℕ) : (fullFace r).val = Finset.univ := rfl

@[simp] theorem mapFace_fullFace (p : Equiv.Perm (Fin r)) :
    mapFace p.toEmbedding (fullFace r) = fullFace r := by
  apply Subtype.ext
  exact Finset.image_univ_of_surjective p.surjective

/-- A fixed actual enumeration of an exact-rank face.  The sampling
identities below also hold with every other enumeration of the same face. -/
def topEnumeration (e : TopFace (k + 1) V) : Fin (k + 1) ↪ V :=
  (Finset.equivFinOfCardEq e.property).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ e.val))

theorem topEnumeration_image [DecidableEq V] (e : TopFace (k + 1) V) :
    KGraph.tupleEdge (topEnumeration e) = e.val :=
  KGraph.tupleEdge_equiv e.val (Finset.equivFinOfCardEq e.property).symm

/-- Assemble actual lower colors and top uniforms into the lifted color
array.  This function does not require any model or prescribed law. -/
def assembleLift [DecidableEq V] (g : D → C)
    (T : Array k (Fin (k + 1)) D → I → C)
    (p : Array k V D × (TopFace (k + 1) V → I)) : Array (k + 1) V C :=
  combineRanks (fun e => g (p.1 e),
    fun e => T (relabel (topEnumeration e) p.1) (p.2 e))

theorem measurable_assembleLift [DecidableEq V] [MeasurableSpace C] [MeasurableSpace D]
    (g : D → C) (hg : Measurable g)
    (T : Array k (Fin (k + 1)) D → I → C) (hT : Measurable (uncurry T)) :
    Measurable (assembleLift (V := V) g T) := by
  apply measurable_combineRanks.comp
  apply Measurable.prodMk
  · exact .of_eval fun e => hg.comp ((measurable_pi_apply e).comp measurable_fst)
  · exact .of_eval fun e => hT.comp
      (((measurable_relabel (topEnumeration e)).comp measurable_fst).prodMk
        ((measurable_pi_apply e).comp measurable_snd))

section Values

variable [MeasurableSpace D] (M : SubsetArrayModel k D)
  (g : D → C) (T : Array k (Fin (k + 1)) D → I → C)

/-- The top-rank value: generate all lower colors and apply the supplied
sampler using the independent full-face uniform coordinate. -/
def liftTopValue (u : Array (k + 1) (Fin (k + 1)) I) : C :=
  T (M.sample (lowerCoordinates u)) (u (fullFace (k + 1)))

theorem measurable_liftTopValue [MeasurableSpace C]
    (hT : Measurable (uncurry T)) : Measurable (M.liftTopValue T) :=
  hT.comp ((M.measurable_sample.comp measurable_lowerCoordinates).prodMk
    (measurable_pi_apply _))

/-- The full-face coordinate is fixed by vertex permutations, and the
generated lower array transforms by the same relabeling. -/
theorem liftTopValue_symmetric
    (hT : ∀ (p : Equiv.Perm (Fin (k + 1))) x u,
      T (relabel p.toEmbedding x) u = T x u)
    (p : Equiv.Perm (Fin (k + 1))) (u : Array (k + 1) (Fin (k + 1)) I) :
    M.liftTopValue T (relabel p.toEmbedding u) = M.liftTopValue T u := by
  simp only [liftTopValue, lowerCoordinates_relabel, M.sample_relabel,
    relabel_apply, mapFace_fullFace]
  exact hT p _ _

/-- The function family of the rank lift.  At the new highest rank it
uses `liftTopValue`; every previous rank uses the original model and `g`. -/
def liftValue (r : ℕ) (hr : r ≤ k + 1) (u : Array r (Fin r) I) : C :=
  if h : r = k + 1 then M.liftTopValue T (h ▸ u)
  else g (M.value r (by omega) u)

theorem liftValue_of_le (hr : r ≤ k) (hr' : r ≤ k + 1)
    (u : Array r (Fin r) I) :
    M.liftValue g T r hr' u = g (M.value r hr u) := by
  have h : r ≠ k + 1 := by omega
  simp only [liftValue, dite_eq_right h]

@[simp] theorem liftValue_top (u : Array (k + 1) (Fin (k + 1)) I) :
    M.liftValue g T (k + 1) (Nat.le_refl _) u = M.liftTopValue T u := by
  simp [liftValue]

/-- Each actual lifted value is measurable. -/
theorem measurable_liftValue [MeasurableSpace C] (hg : Measurable g)
    (hT : Measurable (uncurry T)) (r : ℕ) (hr : r ≤ k + 1) :
    Measurable (M.liftValue g T r hr) := by
  by_cases h : r = k + 1
  · subst r
    have hf : M.liftValue g T (k + 1) hr = M.liftTopValue T := by
      funext u
      exact M.liftValue_top g T u
    rw [hf]
    exact M.measurable_liftTopValue T hT
  · have hrk : r ≤ k := by omega
    have hf : M.liftValue g T r hr = g ∘ M.value r hrk := by
      funext u
      exact M.liftValue_of_le g T hrk hr u
    rw [hf]
    exact hg.comp (M.measurable_value r hrk)

/-- Pointwise relabeling invariance holds at every rank of the actual lift. -/
theorem liftValue_symmetric
    (hT : ∀ (p : Equiv.Perm (Fin (k + 1))) x u,
      T (relabel p.toEmbedding x) u = T x u)
    (r : ℕ) (hr : r ≤ k + 1) (p : Equiv.Perm (Fin r)) (u : Array r (Fin r) I) :
    M.liftValue g T r hr (relabel p.toEmbedding u) = M.liftValue g T r hr u := by
  by_cases h : r = k + 1
  · subst r
    simpa only [liftValue_top] using M.liftTopValue_symmetric T hT p u
  · have hrk : r ≤ k := by omega
    simpa only [M.liftValue_of_le g T hrk hr] using
      congrArg g (M.symmetric r hrk p u)

end Values

section Model

variable [MeasurableSpace C] [MeasurableSpace D]
  (M : SubsetArrayModel k D) (g : D → C) (hg : Measurable g)
  (T : Array k (Fin (k + 1)) D → I → C) (hT : Measurable (uncurry T))
  (hsym : ∀ (p : Equiv.Perm (Fin (k + 1))) x u,
    T (relabel p.toEmbedding x) u = T x u)

/-- A concrete model at rank `k + 1`, built from the lower model, the
measurable output-color map, and the symmetric top sampler. -/
def lift : SubsetArrayModel (k + 1) C where
  value := M.liftValue g T
  measurable_value := M.measurable_liftValue g T hg hT
  symmetric := M.liftValue_symmetric g T hsym

theorem lift_value_of_le (hr : r ≤ k) (hr' : r ≤ k + 1)
    (u : Array r (Fin r) I) :
    (M.lift g hg T hT hsym).value r hr' u = g (M.value r hr u) :=
  M.liftValue_of_le g T hr hr' u

@[simp] theorem lift_value_top (u : Array (k + 1) (Fin (k + 1)) I) :
    (M.lift g hg T hT hsym).value (k + 1) (Nat.le_refl _) u =
      T (M.sample (lowerCoordinates u)) (u (fullFace (k + 1))) :=
  M.liftValue_top g T u

/-- On each lower face, the actual lifted sample is the color map of
the actual lower-model sample from the restricted uniform coordinates. -/
theorem lift_sample_lower [DecidableEq V] (u : Array (k + 1) V I) (e : Face k V) :
    (M.lift g hg T hT hsym).sample u (raiseFace (Nat.le_succ k) e) =
      g (M.sample (lowerCoordinates u) e) := by
  exact M.lift_value_of_le g hg T hT hsym e.property
    (e.property.trans (Nat.le_succ k))
    (coordinatesAlong (e.property.trans (Nat.le_succ k)) (enumeration e) u)

/-- The complete array of lower-rank sampled colors agrees pointwise
with the mapped lower-model sample. -/
theorem lowerCoordinates_lift_sample [DecidableEq V] (u : Array (k + 1) V I) :
    lowerCoordinates ((M.lift g hg T hT hsym).sample u) =
      fun e => g (M.sample (lowerCoordinates u) e) := by
  funext e
  exact M.lift_sample_lower g hg T hT hsym u e

/-- On a top face, any injective enumeration reads the same actual
lower colors and uses precisely that face's own uniform coordinate. -/
theorem lift_sample_top_of_enumeration [DecidableEq V]
    (u : Array (k + 1) V I) (e : Face (k + 1) V) (f : Fin (k + 1) ↪ V)
    (hf : KGraph.tupleEdge f = e.val) :
    (M.lift g hg T hT hsym).sample u e =
      T (relabel f (M.sample (lowerCoordinates u))) (u e) := by
  rw [(M.lift g hg T hT hsym).sample_apply_of_enumeration u e (Nat.le_refl _) f hf,
    M.lift_value_top g hg T hT hsym]
  have hface : mapFace f (raiseFace (Nat.le_refl (k + 1)) (fullFace (k + 1))) = e :=
    Subtype.ext hf
  change T (M.sample (relabel f (lowerCoordinates u))) (u _) = _
  rw [M.sample_relabel f, hface]

/-- Sampling the full standard face recovers exactly the supplied
top sampler applied to the generated lower colors and the full-face coin. -/
theorem lift_sample_fullFace (u : Array (k + 1) (Fin (k + 1)) I) :
    (M.lift g hg T hT hsym).sample u (fullFace (k + 1)) =
      T (M.sample (lowerCoordinates u)) (u (fullFace (k + 1))) := by
  simpa only [relabel_refl] using
    M.lift_sample_top_of_enumeration g hg T hT hsym u (fullFace (k + 1))
      (Function.Embedding.refl _)
      (Finset.image_univ_of_surjective (fun x => ⟨x, rfl⟩))

/-- The lifted model's complete lower-rank sample in the global rank-split
interface is the mapped lower-model sample. -/
theorem lowerRank_lift_sample [DecidableEq V] (u : Array (k + 1) V I) :
    lowerRank ((M.lift g hg T hT hsym).sample u) =
      fun e => g (M.sample (lowerRank u) e) :=
  M.lowerCoordinates_lift_sample g hg T hT hsym u

/-- The actual top-coordinate sample uses the generated lower model on
that face and precisely the corresponding top uniform coordinate. -/
theorem lift_sample_top [DecidableEq V] (u : Array (k + 1) V I)
    (e : TopFace (k + 1) V) :
    (M.lift g hg T hT hsym).sample u (topFaceEmbedding e) =
      T (relabel (topEnumeration e) (M.sample (lowerRank u))) (topRank u e) :=
  M.lift_sample_top_of_enumeration g hg T hT hsym u (topFaceEmbedding e)
    (topEnumeration e) (topEnumeration_image e)

/-- Exact global formula for every top coordinate of the actual lift. -/
theorem topRank_lift_sample [DecidableEq V] (u : Array (k + 1) V I) :
    topRank ((M.lift g hg T hT hsym).sample u) =
      fun e => T (relabel (topEnumeration e) (M.sample (lowerRank u))) (topRank u e) := by
  funext e
  exact M.lift_sample_top g hg T hT hsym u e

/-- The actual sampled array has exactly these lower and top blocks. -/
theorem rankSplit_lift_sample [DecidableEq V] (u : Array (k + 1) V I) :
    rankSplit ((M.lift g hg T hT hsym).sample u) =
      (fun e => g (M.sample (lowerRank u) e),
        fun e => T (relabel (topEnumeration e) (M.sample (lowerRank u))) (topRank u e)) := by
  rw [rankSplit, M.lowerRank_lift_sample g hg T hT hsym,
    M.topRank_lift_sample g hg T hT hsym]

/-- The complete lifted sample is the actual assembly of the generated
lower model and the disjoint full-face uniform coordinates. -/
theorem sample_lift_eq_assembleLift [DecidableEq V] (u : Array (k + 1) V I) :
    (M.lift g hg T hT hsym).sample u =
      assembleLift g T (M.sample (lowerRank u), topRank u) := by
  calc
    _ = combineRanks (rankSplit ((M.lift g hg T hT hsym).sample u)) :=
      (combineRanks_rankSplit _).symm
    _ = _ := by
      rw [M.rankSplit_lift_sample g hg T hT hsym]
      rfl

/-- Exact law of the actual lifted model: sample the already generated
lower colors, add the genuine independent top uniforms, and assemble.
This is a direct identity of constructed measures, with no law-matching
or conditional-independence premise. -/
theorem infiniteSampleLaw_lift [DecidableEq V] :
    (M.lift g hg T hT hsym).infiniteSampleLaw V =
      ((M.infiniteSampleLaw V).prod
        (Measure.infinitePi (fun _ : TopFace (k + 1) V => (volume : Measure I)))).map
          (assembleLift g T) := by
  let ν₀ : Measure (Array k V I) :=
    Measure.infinitePi (fun _ : Face k V => (volume : Measure I))
  let ν₁ : Measure (TopFace (k + 1) V → I) :=
    Measure.infinitePi (fun _ : TopFace (k + 1) V => (volume : Measure I))
  let ν : Measure (Array (k + 1) V I) :=
    Measure.infinitePi (fun _ : Face (k + 1) V => (volume : Measure I))
  have hM : MeasurePreserving M.sample ν₀ (M.infiniteSampleLaw V) :=
    ⟨M.measurable_sample, rfl⟩
  have hsplit : MeasurePreserving
      (fun u : Array (k + 1) V I => (M.sample (lowerRank u), topRank u))
      ν ((M.infiniteSampleLaw V).prod ν₁) :=
    (hM.prod (MeasurePreserving.id ν₁)).comp measurePreserving_uniform_rankSplit
  change ν.map (M.lift g hg T hT hsym).sample = _
  calc
    _ = ν.map (assembleLift g T ∘
        fun u : Array (k + 1) V I => (M.sample (lowerRank u), topRank u)) := by
      apply congrArg (fun f => ν.map f)
      funext u
      exact M.sample_lift_eq_assembleLift g hg T hT hsym u
    _ = _ := by
      rw [← Measure.map_map (measurable_assembleLift g hg T hT) hsplit.measurable,
        hsplit.map_eq]

end Model

end SingletonTransfer.Structure.ExchangeableArray.SubsetArrayModel
