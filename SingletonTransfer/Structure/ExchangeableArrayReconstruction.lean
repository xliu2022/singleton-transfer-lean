module

public import SingletonTransfer.Structure.ExchangeableArrayInternalization
public import SingletonTransfer.Structure.UniformArrayCoordinates

/-!
# Exact reconstruction of the main array after internalization

Reading the empty auxiliary set from every internalized lower color
recovers the original main lower coordinates.  Adding the actual main top
coordinates therefore reconstructs exactly the main restriction of the
original array.  The reconstruction is an actual measurable function, and
its push-forward identity holds for every source measure.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory Function

variable {k : ℕ} {V A C : Type*}

/-- Forget the auxiliary coordinates of each lower color by reading its
empty auxiliary face. -/
def lowerMainColors (y : Array k V (Finset A → C)) : Array k V C :=
  fun e => y e ∅

theorem measurable_lowerMainColors [MeasurableSpace C] :
    Measurable (lowerMainColors (k := k) (V := V) (A := A) (C := C)) :=
  .of_eval fun e => (measurable_pi_apply ∅).comp (measurable_pi_apply e)

/-- Reconstruct the main array from the internalized lower colors and the
actual main top coordinates. -/
def reconstructMain
    (p : Array k V (Finset A → C) × (TopFace (k + 1) V → C)) :
    Array (k + 1) V C :=
  combineRanks (lowerMainColors p.1, p.2)

theorem measurable_reconstructMain [MeasurableSpace C] :
    Measurable (reconstructMain (k := k) (V := V) (A := A) (C := C)) :=
  measurable_combineRanks.comp
    ((measurable_lowerMainColors.comp measurable_fst).prodMk measurable_snd)

/-- Empty-auxiliary decoding is exactly the main restriction at all
lower ranks, including the empty face. -/
theorem lowerMainColors_internalize [DecidableEq V] [DecidableEq A]
    (c0 : C) (x : Array (k + 1) (V ⊕ A) C) :
    lowerMainColors (internalize c0 x) =
      lowerRank (relabel (Embedding.inl : V ↪ V ⊕ A) x) := by
  funext e
  change internalize c0 x e ∅ = _
  rw [internalize_empty]
  apply congrArg x
  apply Subtype.ext
  change e.val.disjSum (∅ : Finset A) = e.val.image Sum.inl
  rw [Finset.disjSum_empty, Finset.map_eq_image]
  rfl

/-- The actual main restriction is recovered pointwise from its lower
internalized colors and its top coordinates. -/
theorem reconstructMain_internalize [DecidableEq V] [DecidableEq A]
    (c0 : C) (x : Array (k + 1) (V ⊕ A) C) :
    reconstructMain
      (internalize c0 x, topRank (relabel (Embedding.inl : V ↪ V ⊕ A) x)) =
        relabel (Embedding.inl : V ↪ V ⊕ A) x := by
  change combineRanks
    (lowerMainColors (internalize c0 x), topRank (relabel Embedding.inl x)) = _
  rw [lowerMainColors_internalize]
  exact combineRanks_rankSplit _

/-- Exact distributional reconstruction from the true joint law of the
internalized lower array and main top array. -/
theorem map_reconstructMain_internalize [DecidableEq V] [DecidableEq A]
    [MeasurableSpace C] (μ : Measure (Array (k + 1) (V ⊕ A) C)) (c0 : C) :
    (μ.map (fun x =>
      (internalize c0 x, topRank (relabel (Embedding.inl : V ↪ V ⊕ A) x)))).map
        reconstructMain = μ.map (relabel (Embedding.inl : V ↪ V ⊕ A)) := by
  have hm : Measurable (fun x : Array (k + 1) (V ⊕ A) C =>
      (internalize c0 x, topRank (relabel (Embedding.inl : V ↪ V ⊕ A) x))) :=
    (measurable_internalize c0).prodMk
      (measurable_topRank.comp (measurable_relabel Embedding.inl))
  rw [Measure.map_map measurable_reconstructMain hm]
  congr 1
  funext x
  exact reconstructMain_internalize c0 x

end SingletonTransfer.Structure.ExchangeableArray
