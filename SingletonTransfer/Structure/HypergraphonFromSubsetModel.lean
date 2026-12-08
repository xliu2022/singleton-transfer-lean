module

public import SingletonTransfer.Structure.SubsetArrayModel
public import SingletonTransfer.Structure.Hypergraphon
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

/-!
# A genuine hypergraphon obtained from a fixed-global-coordinate array model

Fix the empty-face uniform value. Proper singleton coordinates become the
vertex variables, proper faces of size at least two become the standard
hypergraphon auxiliary variables, and the full-face coordinate is integrated
out as the independent edge coin. The resulting real-valued function is a
measurable, symmetric function taking values in `[0,1]`.

The full-face branch precedes the singleton branch: at rank one the only
nonempty face is the full face, so the vertex variable is unused and the
edge coin supplies that original coordinate. At rank zero the fixed empty
coordinate is retained. The positive-rank hom-density bridge uses this
actual construction.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray.SubsetArrayModel

open MeasureTheory Function
open scoped unitInterval

variable {k : ℕ}

/-- The unique vertex of an actual singleton finite face. -/
def singletonVertex {V : Type*} (s : Finset V) (hs : s.card = 1) : V :=
  Classical.choose (Finset.card_eq_one.mp hs)

theorem singletonVertex_spec {V : Type*} (s : Finset V) (hs : s.card = 1) :
    s = {singletonVertex s hs} := Classical.choose_spec (Finset.card_eq_one.mp hs)

theorem singletonVertex_image {U V : Type*} [DecidableEq V]
    (f : U ↪ V) (s : Finset U) (hs : s.card = 1) :
    singletonVertex (s.image f) (by simpa only [Finset.card_image_of_injective _ f.injective] using hs) =
      f (singletonVertex s hs) := by
  apply Finset.singleton_injective
  calc
    {singletonVertex (s.image f) _} = s.image f := (singletonVertex_spec _ _).symm
    _ = ({singletonVertex s hs} : Finset U).image f :=
      congrArg (fun q : Finset U => q.image f) (singletonVertex_spec s hs)
    _ = {f (singletonVertex s hs)} := Finset.image_singleton f _

/-- The complete local subset input, including the fixed empty face and
one actual full-face coin. Full rank is tested before singleton rank. -/
def completeEdgeInput (a : I) (x : Hypergraphon.Coordinates k (Fin k) I) (t : I) :
    Array k (Fin k) I := by
  classical
  intro e
  exact if h0 : e.val.card = 0 then a
    else if htop : e.val.card = k then t
    else if h1 : e.val.card = 1 then x.1 (singletonVertex e.val h1)
    else x.2 ⟨e.val, by have he := e.property; omega⟩

theorem completeEdgeInput_of_zero (a : I) (x : Hypergraphon.Coordinates k (Fin k) I)
    (t : I) (e : Face k (Fin k)) (h0 : e.val.card = 0) :
    completeEdgeInput a x t e = a := by
  unfold completeEdgeInput
  rw [dite_eq_left h0]

theorem completeEdgeInput_of_full (a : I) (x : Hypergraphon.Coordinates k (Fin k) I)
    (t : I) (e : Face k (Fin k)) (h0 : e.val.card ≠ 0) (htop : e.val.card = k) :
    completeEdgeInput a x t e = t := by
  unfold completeEdgeInput
  rw [dite_eq_right h0, dite_eq_left htop]

theorem completeEdgeInput_of_singleton (a : I) (x : Hypergraphon.Coordinates k (Fin k) I)
    (t : I) (e : Face k (Fin k)) (htop : e.val.card ≠ k) (h1 : e.val.card = 1) :
    completeEdgeInput a x t e = x.1 (singletonVertex e.val h1) := by
  have h0 : e.val.card ≠ 0 := by omega
  unfold completeEdgeInput
  rw [dite_eq_right h0, dite_eq_right htop, dite_eq_left h1]

theorem completeEdgeInput_of_aux (a : I) (x : Hypergraphon.Coordinates k (Fin k) I)
    (t : I) (e : Face k (Fin k)) (he : 2 ≤ e.val.card ∧ e.val.card < k) :
    completeEdgeInput a x t e = x.2 ⟨e.val, he⟩ := by
  have h0 : e.val.card ≠ 0 := by omega
  have htop : e.val.card ≠ k := by omega
  have h1 : e.val.card ≠ 1 := by omega
  unfold completeEdgeInput
  rw [dite_eq_right h0, dite_eq_right htop, dite_eq_right h1]

theorem measurable_completeEdgeInput (a : I) :
    Measurable (fun p : Hypergraphon.Coordinates k (Fin k) I × I =>
      completeEdgeInput a p.1 p.2) := by
  classical
  apply Measurable.of_eval
  intro e
  by_cases h0 : e.val.card = 0
  · simpa only [completeEdgeInput_of_zero _ _ _ _ h0] using
      (measurable_const : Measurable (fun _ : Hypergraphon.Coordinates k (Fin k) I × I => a))
  by_cases htop : e.val.card = k
  · simpa only [completeEdgeInput_of_full _ _ _ _ h0 htop] using
      (measurable_snd : Measurable (fun p : Hypergraphon.Coordinates k (Fin k) I × I => p.2))
  by_cases h1 : e.val.card = 1
  · simpa only [completeEdgeInput_of_singleton _ _ _ _ htop h1, Function.comp_def] using
      ((measurable_pi_apply (singletonVertex e.val h1)).comp
        (measurable_fst.comp (measurable_fst :
          Measurable (fun p : Hypergraphon.Coordinates k (Fin k) I × I => p.1))))
  · have he : 2 ≤ e.val.card ∧ e.val.card < k := by have hh := e.property; omega
    simpa only [completeEdgeInput_of_aux _ _ _ _ he, Function.comp_def] using
      ((measurable_pi_apply (⟨e.val, he⟩ :
        Hypergraphon.AuxFace k (Fin k))).comp
        (measurable_snd.comp (measurable_fst :
          Measurable (fun p : Hypergraphon.Coordinates k (Fin k) I × I => p.1))))

/-- Every finite permutation moves the proper coordinates exactly as it
moves the corresponding actual subset input; the empty and full values stay fixed. -/
theorem completeEdgeInput_relabel (a : I) (p : Equiv.Perm (Fin k))
    (x : Hypergraphon.Coordinates k (Fin k) I) (t : I) :
    completeEdgeInput a (Hypergraphon.restrict p.toEmbedding x) t =
      relabel p.toEmbedding (completeEdgeInput a x t) := by
  classical
  funext e
  have hcard := mapFace_card p.toEmbedding e
  rw [relabel_apply]
  by_cases h0 : e.val.card = 0
  · rw [completeEdgeInput_of_zero _ _ _ _ h0,
      completeEdgeInput_of_zero _ _ _ _ (hcard.trans h0)]
  have h0' : (mapFace p.toEmbedding e).val.card ≠ 0 := fun h => h0 (hcard.symm.trans h)
  by_cases htop : e.val.card = k
  · rw [completeEdgeInput_of_full _ _ _ _ h0 htop,
      completeEdgeInput_of_full _ _ _ _ h0' (hcard.trans htop)]
  have htop' : (mapFace p.toEmbedding e).val.card ≠ k := fun h => htop (hcard.symm.trans h)
  by_cases h1 : e.val.card = 1
  · rw [completeEdgeInput_of_singleton _ _ _ _ htop h1,
      completeEdgeInput_of_singleton _ _ _ _ htop' (hcard.trans h1)]
    exact congrArg x.1 (singletonVertex_image p.toEmbedding e.val h1).symm
  · have he : 2 ≤ e.val.card ∧ e.val.card < k := by have hh := e.property; omega
    have he' : 2 ≤ (mapFace p.toEmbedding e).val.card ∧
        (mapFace p.toEmbedding e).val.card < k := by simpa only [hcard] using he
    rw [completeEdgeInput_of_aux _ _ _ _ he, completeEdgeInput_of_aux _ _ _ _ he']
    apply congrArg x.2
    apply Subtype.ext
    exact Finset.map_eq_image _ _

/-- The genuine top-color indicator before the full-face coin is integrated out. -/
def edgeIndicator (M : SubsetArrayModel k Bool) (a : I)
    (x : Hypergraphon.Coordinates k (Fin k) I) (t : I) : ℝ :=
  if M.value k le_rfl (completeEdgeInput a x t) = true then 1 else 0

theorem measurable_edgeIndicator (M : SubsetArrayModel k Bool) (a : I) :
    Measurable (fun p : Hypergraphon.Coordinates k (Fin k) I × I =>
      M.edgeIndicator a p.1 p.2) := by
  have hm := (M.measurable_value k le_rfl).comp (measurable_completeEdgeInput a)
  exact measurable_const.ite (hm (MeasurableSet.of_discrete (s := {true}))) measurable_const

theorem edgeIndicator_nonneg (M : SubsetArrayModel k Bool) (a : I)
    (x : Hypergraphon.Coordinates k (Fin k) I) (t : I) : 0 ≤ M.edgeIndicator a x t := by
  unfold edgeIndicator
  split <;> norm_num

theorem edgeIndicator_le_one (M : SubsetArrayModel k Bool) (a : I)
    (x : Hypergraphon.Coordinates k (Fin k) I) (t : I) : M.edgeIndicator a x t ≤ 1 := by
  unfold edgeIndicator
  split <;> norm_num

theorem integrable_edgeIndicator (M : SubsetArrayModel k Bool) (a : I)
    (x : Hypergraphon.Coordinates k (Fin k) I) :
    Integrable (M.edgeIndicator a x) (volume : Measure I) := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact ((M.measurable_edgeIndicator a).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (M.edgeIndicator_nonneg a x t)] using
        M.edgeIndicator_le_one a x t

theorem edgeIndicator_relabel (M : SubsetArrayModel k Bool) (a : I)
    (p : Equiv.Perm (Fin k)) (x : Hypergraphon.Coordinates k (Fin k) I) (t : I) :
    M.edgeIndicator a (Hypergraphon.restrict p.toEmbedding x) t = M.edgeIndicator a x t := by
  simp only [edgeIndicator, completeEdgeInput_relabel, M.symmetric]

/-- Integrate the actual full-face coin of the Boolean subset model. -/
def toHypergraphon (M : SubsetArrayModel k Bool) (a : I) : Hypergraphon k I where
  value x := ∫ t, M.edgeIndicator a x t
  measurable_value := (M.measurable_edgeIndicator a).stronglyMeasurable.integral_prod_right'.measurable
  nonneg x := integral_nonneg (M.edgeIndicator_nonneg a x)
  le_one x := by
    have h := integral_mono (M.integrable_edgeIndicator a x) (integrable_const (1 : ℝ))
      (M.edgeIndicator_le_one a x)
    simpa using h
  symmetric p x := integral_congr_ae (Filter.Eventually.of_forall (M.edgeIndicator_relabel a p x))

@[simp] theorem toHypergraphon_value (M : SubsetArrayModel k Bool) (a : I)
    (x : Hypergraphon.Coordinates k (Fin k) I) :
    (M.toHypergraphon a).value x = ∫ t, M.edgeIndicator a x t := rfl

/-- The edge-level kernel value is exactly the original Boolean edge event's
probability under its full-face uniform coordinate. -/
theorem toHypergraphon_value_eq_true_probability (M : SubsetArrayModel k Bool) (a : I)
    (x : Hypergraphon.Coordinates k (Fin k) I) :
    (M.toHypergraphon a).value x = (volume : Measure I).real
      {t | M.value k le_rfl (completeEdgeInput a x t) = true} := by
  have hm : Measurable (fun t : I => M.value k le_rfl (completeEdgeInput a x t)) :=
    ((M.measurable_value k le_rfl).comp (measurable_completeEdgeInput a)).comp
      (measurable_const.prodMk measurable_id)
  have hs : MeasurableSet {t | M.value k le_rfl (completeEdgeInput a x t) = true} := by
    convert hm (MeasurableSet.of_discrete (s := {true})) using 1
    ext t
    simp
  simpa only [toHypergraphon_value, edgeIndicator, Set.indicator, Set.mem_ofPred_eq,
    Pi.one_apply] using (integral_indicator_one (μ := (volume : Measure I)) hs)

end SingletonTransfer.Structure.ExchangeableArray.SubsetArrayModel
