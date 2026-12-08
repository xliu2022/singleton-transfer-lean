module

public import SingletonTransfer.Structure.SubsetArrayModel
public import SingletonTransfer.Structure.InfiniteProductSplit

/-!
# Actual lower-rank and top-rank coordinate splitting

An array of rank at most `k + 1` is exactly its lower-rank array together
with its coordinates on `(k + 1)`-element faces.  For the genuine product
of independent uniform coordinates, these two blocks have exactly the
product of their separate uniform product laws.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory
open scoped unitInterval

variable {k : ℕ} {V C : Type*}

/-- Actual unordered faces of one exact rank. -/
abbrev TopFace (r : ℕ) (V : Type*) := {e : Finset V // e.card = r}

/-- The genuine inclusion of exact-rank faces in the bounded-rank faces. -/
def topFaceEmbedding : TopFace k V ↪ Face k V where
  toFun e := ⟨e.val, e.property.le⟩
  inj' := by
    intro e f h
    apply Subtype.ext
    exact congrArg (fun a : Face k V => a.val) h

@[simp] theorem topFaceEmbedding_val (e : TopFace k V) :
    (topFaceEmbedding e).val = e.val := rfl

/-- Restricting a bounded-rank array to the lower ranks. -/
def lowerRank (x : Array (k + 1) V C) : Array k V C :=
  fun e => x (SubsetArrayModel.raiseFace (Nat.le_succ k) e)

/-- Restricting a bounded-rank array to its exact top rank. -/
def topRank (x : Array (k + 1) V C) : TopFace (k + 1) V → C :=
  fun e => x (topFaceEmbedding e)

/-- Separating all actual coordinates according to their rank. -/
def rankSplit (x : Array (k + 1) V C) : Array k V C × (TopFace (k + 1) V → C) :=
  (lowerRank x, topRank x)

theorem measurable_lowerRank [MeasurableSpace C] :
    Measurable (lowerRank (k := k) (V := V) (C := C)) :=
  .of_eval fun _ => measurable_pi_apply _

theorem measurable_topRank [MeasurableSpace C] :
    Measurable (topRank (k := k) (V := V) (C := C)) :=
  .of_eval fun _ => measurable_pi_apply _

theorem measurable_rankSplit [MeasurableSpace C] :
    Measurable (rankSplit (k := k) (V := V) (C := C)) :=
  measurable_lowerRank.prodMk measurable_topRank

/-- Reassembling an array from its actual lower and top coordinates. -/
def combineRanks (p : Array k V C × (TopFace (k + 1) V → C)) : Array (k + 1) V C :=
  fun e => if h : e.val.card ≤ k then p.1 ⟨e.val, h⟩ else
    p.2 ⟨e.val, by have he := e.property; omega⟩

theorem measurable_combineRanks [MeasurableSpace C] :
    Measurable (combineRanks (k := k) (V := V) (C := C)) := by
  apply Measurable.of_eval
  intro e
  by_cases h : e.val.card ≤ k
  · simpa only [combineRanks, dite_eq_left h, Function.comp_def] using
      (measurable_pi_apply (⟨e.val, h⟩ : Face k V)).comp
        (measurable_fst : Measurable (Prod.fst :
          Array k V C × (TopFace (k + 1) V → C) → Array k V C))
  · simpa only [combineRanks, dite_eq_right h, Function.comp_def] using
      (measurable_pi_apply (⟨e.val, by have he := e.property; omega⟩ :
        TopFace (k + 1) V)).comp
        (measurable_snd : Measurable (Prod.snd :
          Array k V C × (TopFace (k + 1) V → C) → (TopFace (k + 1) V → C)))

@[simp] theorem lowerRank_combineRanks
    (p : Array k V C × (TopFace (k + 1) V → C)) :
    lowerRank (combineRanks p) = p.1 := by
  funext e
  unfold lowerRank combineRanks
  split
  · rfl
  · rename_i h
    exact (h e.property).elim

@[simp] theorem topRank_combineRanks
    (p : Array k V C × (TopFace (k + 1) V → C)) :
    topRank (combineRanks p) = p.2 := by
  funext e
  have h : ¬e.val.card ≤ k := by rw [e.property]; omega
  unfold topRank combineRanks
  split
  · rename_i h'
    exact (h h').elim
  · rfl

@[simp] theorem combineRanks_rankSplit (x : Array (k + 1) V C) :
    combineRanks (rankSplit x) = x := by
  funext e
  by_cases h : e.val.card ≤ k
  · simp only [combineRanks, dite_eq_left h, rankSplit, lowerRank]
    rfl
  · simp only [combineRanks, dite_eq_right h, rankSplit, topRank]
    rfl

@[simp] theorem rankSplit_combineRanks
    (p : Array k V C × (TopFace (k + 1) V → C)) :
    rankSplit (combineRanks p) = p := by
  simp only [rankSplit, lowerRank_combineRanks, topRank_combineRanks]

/-- Exact measurable equivalence between a full array and its two rank blocks. -/
def rankSplitEquiv [MeasurableSpace C] :
    Array (k + 1) V C ≃ᵐ Array k V C × (TopFace (k + 1) V → C) where
  toFun := rankSplit
  invFun := combineRanks
  left_inv := combineRanks_rankSplit
  right_inv := rankSplit_combineRanks
  measurable_toFun := measurable_rankSplit
  measurable_invFun := measurable_combineRanks

/-- Different ranks are disjoint actual embedded coordinate blocks. -/
theorem lower_top_coordinate_disjoint :
    Disjoint (Set.range (SubsetArrayModel.raiseFace (V := V) (Nat.le_succ k)))
      (Set.range (topFaceEmbedding (k := k + 1) (V := V))) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨e, rfl⟩ ⟨f, hf⟩
  have hv : f.val = e.val := congrArg (fun a : Face (k + 1) V => a.val) hf
  have he := e.property
  rw [← hv, f.property] at he
  omega

/-- The actual full uniform product splits into independent lower and top
uniform products, including the global empty-face coordinate in the lower block. -/
theorem uniform_rankSplit_map :
    (Measure.infinitePi (fun _ : Face (k + 1) V => (volume : Measure I))).map rankSplit =
      (Measure.infinitePi (fun _ : Face k V => (volume : Measure I))).prod
        (Measure.infinitePi (fun _ : TopFace (k + 1) V => (volume : Measure I))) :=
  infinitePi_map_embedding_blocks (fun _ : Face (k + 1) V => (volume : Measure I))
    (SubsetArrayModel.raiseFace (Nat.le_succ k)) topFaceEmbedding
    lower_top_coordinate_disjoint

/-- Measure-preserving form of the actual rank split. -/
theorem measurePreserving_uniform_rankSplit :
    MeasurePreserving (rankSplit (k := k) (V := V) (C := I))
      (Measure.infinitePi (fun _ : Face (k + 1) V => (volume : Measure I)))
      ((Measure.infinitePi (fun _ : Face k V => (volume : Measure I))).prod
        (Measure.infinitePi (fun _ : TopFace (k + 1) V => (volume : Measure I)))) :=
  ⟨measurable_rankSplit, uniform_rankSplit_map⟩

end SingletonTransfer.Structure.ExchangeableArray
