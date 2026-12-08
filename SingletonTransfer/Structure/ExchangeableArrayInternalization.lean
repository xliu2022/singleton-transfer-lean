module

public import SingletonTransfer.Structure.ExchangeableArrayIndices
public import Mathlib.Data.Finset.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Tactic

/-!
# Actual rank reduction by internalizing auxiliary coordinates

For an array of rank at most `k + 1` on `V ⊕ A`, the color of a lower
face `a` is the function on finite auxiliary sets `b` that reads the original
coordinate `a ⊕ b` when its total rank is allowed, and is the specified
default color otherwise.  All mixed ranks and pure auxiliary coordinates
are retained, including the empty lower face.

The encoding is measurable and commutes with relabeling the main vertices
while fixing the auxiliary vertices.  Thus it sends an actual exchangeable
measure to an actual exchangeable measure.  Every original coordinate
except a pure main face of full rank can be decoded measurably.

This is a coordinate encoding, not an exchangeable-array representation
or a randomization theorem.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory

universe u v w z
variable {k : ℕ} {V : Type u} {W : Type v} {A : Type w} {C : Type z}

/-- The actual mixed source face read by a lower face and an auxiliary set. -/
def internalFace (a : Face k V) (b : Finset A)
    (h : a.val.card + b.card ≤ k + 1) : Face (k + 1) (V ⊕ A) :=
  ⟨a.val.disjSum b, by simpa only [Finset.card_disjSum] using h⟩

@[simp]
theorem internalFace_val (a : Face k V) (b : Finset A)
    (h : a.val.card + b.card ≤ k + 1) :
    (internalFace a b h).val = a.val.disjSum b := rfl

@[simp]
theorem internalFace_card (a : Face k V) (b : Finset A)
    (h : a.val.card + b.card ≤ k + 1) :
    (internalFace a b h).val.card = a.val.card + b.card := Finset.card_disjSum _ _

theorem internalFace_val_eq_union [DecidableEq V] [DecidableEq A]
    (a : Face k V) (b : Finset A) (h : a.val.card + b.card ≤ k + 1) :
    (internalFace a b h).val =
      a.val.map Function.Embedding.inl ∪ b.map Function.Embedding.inr := by
  ext x
  rcases x with x | x <;> simp [internalFace]

@[simp]
theorem internalFace_toLeft (a : Face k V) (b : Finset A)
    (h : a.val.card + b.card ≤ k + 1) :
    (internalFace a b h).val.toLeft = a.val := Finset.toLeft_disjSum

@[simp]
theorem internalFace_toRight (a : Face k V) (b : Finset A)
    (h : a.val.card + b.card ≤ k + 1) :
    (internalFace a b h).val.toRight = b := Finset.toRight_disjSum

/-- Pack every admissible auxiliary face into the color of its main face. -/
def internalize (c0 : C) (x : Array (k + 1) (V ⊕ A) C) :
    Array k V (Finset A → C) :=
  fun a b => if h : a.val.card + b.card ≤ k + 1 then x (internalFace a b h) else c0

theorem internalize_of_admissible (c0 : C) (x : Array (k + 1) (V ⊕ A) C)
    (a : Face k V) (b : Finset A) (h : a.val.card + b.card ≤ k + 1) :
    internalize c0 x a b = x (internalFace a b h) := dite_eq_left h

theorem internalize_of_inadmissible (c0 : C) (x : Array (k + 1) (V ⊕ A) C)
    (a : Face k V) (b : Finset A) (h : ¬ a.val.card + b.card ≤ k + 1) :
    internalize c0 x a b = c0 := dite_eq_right h

/-- The empty auxiliary coordinate retains the original lower main color. -/
theorem internalize_empty (c0 : C) (x : Array (k + 1) (V ⊕ A) C)
    (a : Face k V) :
    internalize c0 x a ∅ = x (internalFace a ∅ (by
      simpa only [Finset.card_empty, Nat.add_zero] using a.property.trans (Nat.le_succ k))) :=
  internalize_of_admissible c0 x a ∅ _

theorem measurable_internalize [MeasurableSpace C] (c0 : C) :
    Measurable (internalize (k := k) (V := V) (A := A) c0) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  by_cases h : a.val.card + b.card ≤ k + 1
  · simpa only [internalize, dite_eq_left h] using measurable_pi_apply (internalFace a b h)
  · simpa only [internalize, dite_eq_right h] using
      (measurable_const : Measurable (fun _ : Array (k + 1) (V ⊕ A) C => c0))

/-- Main-vertex relabeling leaves the auxiliary part of each mixed face fixed. -/
theorem internalFace_map_main [DecidableEq V] [DecidableEq W] [DecidableEq A]
    (p : V ≃ W) (a : Face k V) (b : Finset A)
    (h : a.val.card + b.card ≤ k + 1) :
    mapFace (Equiv.sumCongr p (Equiv.refl A)).toEmbedding (internalFace a b h) =
      internalFace (mapFace p.toEmbedding a) b (by simpa only [mapFace_card] using h) := by
  apply Subtype.ext
  ext x
  rcases x with x | x <;>
    simp [mapFace_val, internalFace, Finset.mem_image, Finset.mem_disjSum]

/-- Exact equivariance of the actual rank-reducing encoding. -/
theorem internalize_relabel [DecidableEq V] [DecidableEq W] [DecidableEq A]
    (c0 : C) (p : V ≃ W) (x : Array (k + 1) (W ⊕ A) C) :
    internalize c0 (relabel (Equiv.sumCongr p (Equiv.refl A)).toEmbedding x) =
      relabel p.toEmbedding (internalize c0 x) := by
  funext a b
  change internalize c0 (relabel (Equiv.sumCongr p (Equiv.refl A)).toEmbedding x) a b =
    internalize c0 x (mapFace p.toEmbedding a) b
  by_cases h : a.val.card + b.card ≤ k + 1
  · have h' : (mapFace p.toEmbedding a).val.card + b.card ≤ k + 1 := by
      simpa only [mapFace_card] using h
    rw [internalize_of_admissible _ _ _ _ h,
      internalize_of_admissible _ _ _ _ h', relabel_apply, internalFace_map_main]
  · have h' : ¬ (mapFace p.toEmbedding a).val.card + b.card ≤ k + 1 := by
      simpa only [mapFace_card] using h
    rw [internalize_of_inadmissible _ _ _ _ h,
      internalize_of_inadmissible _ _ _ _ h']

/-- The pushforward of an actual exchangeable law under internalization
is exchangeable under every permutation of the main vertices. -/
theorem IsExchangeable.map_internalize [DecidableEq V] [DecidableEq A]
    [MeasurableSpace C] {μ : Measure (Array (k + 1) (V ⊕ A) C)}
    (hμ : IsExchangeable μ) (c0 : C) : IsExchangeable (μ.map (internalize c0)) := by
  intro p
  calc
    (μ.map (internalize c0)).map (relabel p.toEmbedding) =
        μ.map (relabel p.toEmbedding ∘ internalize c0) :=
      Measure.map_map (measurable_relabel p.toEmbedding) (measurable_internalize c0)
    _ = μ.map (internalize c0 ∘ relabel (Equiv.sumCongr p (Equiv.refl A)).toEmbedding) := by
      congr 1
      funext x
      exact (internalize_relabel c0 p x).symm
    _ = (μ.map (relabel (Equiv.sumCongr p (Equiv.refl A)).toEmbedding)).map
        (internalize c0) :=
      (Measure.map_map (measurable_internalize c0)
        (measurable_relabel (Equiv.sumCongr p (Equiv.refl A)).toEmbedding)).symm
    _ = μ.map (internalize c0) := by rw [hμ (Equiv.sumCongr p (Equiv.refl A))]

theorem isProbabilityMeasure_map_internalize [MeasurableSpace C]
    (μ : Measure (Array (k + 1) (V ⊕ A) C)) [IsProbabilityMeasure μ] (c0 : C) :
    IsProbabilityMeasure (μ.map (internalize c0)) := by infer_instance

/-- The only source coordinates not retained are full-rank pure main faces. -/
def IsMainTopFace (e : Face (k + 1) (V ⊕ A)) : Prop :=
  e.val.toRight = ∅ ∧ e.val.card = k + 1

theorem left_card_le_iff_not_mainTop (e : Face (k + 1) (V ⊕ A)) :
    e.val.toLeft.card ≤ k ↔ ¬ IsMainTopFace e := by
  have hsum := Finset.card_toLeft_add_card_toRight (u := e.val)
  have htotal := e.property
  constructor
  · intro hleft htop
    have hz : e.val.toRight.card = 0 := by rw [htop.1]; rfl
    have ht := htop.2
    omega
  · intro htop
    by_contra hleft
    have hz : e.val.toRight.card = 0 := by omega
    have ht : e.val.card = k + 1 := by omega
    exact htop ⟨Finset.card_eq_zero.mp hz, ht⟩

/-- Read a retained source coordinate from the lower array by its unique
main/auxiliary decomposition. -/
def decodeInternalizedFace (e : Face (k + 1) (V ⊕ A))
    (he : e.val.toLeft.card ≤ k) (y : Array k V (Finset A → C)) : C :=
  y ⟨e.val.toLeft, he⟩ e.val.toRight

theorem measurable_decodeInternalizedFace [MeasurableSpace C]
    (e : Face (k + 1) (V ⊕ A)) (he : e.val.toLeft.card ≤ k) :
    Measurable (decodeInternalizedFace (C := C) e he) :=
  (measurable_pi_apply e.val.toRight).comp
    (measurable_pi_apply (⟨e.val.toLeft, he⟩ : Face k V))

@[simp]
theorem decodeInternalizedFace_internalize (c0 : C)
    (x : Array (k + 1) (V ⊕ A) C) (e : Face (k + 1) (V ⊕ A))
    (he : e.val.toLeft.card ≤ k) :
    decodeInternalizedFace e he (internalize c0 x) = x e := by
  have h : e.val.toLeft.card + e.val.toRight.card ≤ k + 1 := by
    simpa only [Finset.card_toLeft_add_card_toRight] using e.property
  change internalize c0 x ⟨e.val.toLeft, he⟩ e.val.toRight = x e
  rw [internalize_of_admissible _ _ _ _ h]
  congr 1
  apply Subtype.ext
  exact Finset.toLeft_disjSum_toRight

/-- Every valid individual read is a retained coordinate of the source. -/
theorem internalFace_left_card_le (a : Face k V) (b : Finset A)
    (h : a.val.card + b.card ≤ k + 1) : (internalFace a b h).val.toLeft.card ≤ k := by
  simpa only [internalFace_toLeft] using a.property

/-- Equality on exactly the retained source coordinates implies equality
of every internalized color coordinate, including any finite selection. -/
theorem internalize_congr (c0 : C) {x y : Array (k + 1) (V ⊕ A) C}
    (hxy : ∀ e, e.val.toLeft.card ≤ k → x e = y e) :
    internalize c0 x = internalize c0 y := by
  funext a b
  by_cases h : a.val.card + b.card ≤ k + 1
  · rw [internalize_of_admissible _ _ _ _ h, internalize_of_admissible _ _ _ _ h]
    exact hxy _ (internalFace_left_card_le a b h)
  · rw [internalize_of_inadmissible _ _ _ _ h, internalize_of_inadmissible _ _ _ _ h]

/-- The encoding preserves precisely all coordinates other than full-rank
pure main faces; it forgets no lower-rank or mixed coordinate. -/
theorem internalize_eq_iff (c0 : C) (x y : Array (k + 1) (V ⊕ A) C) :
    internalize c0 x = internalize c0 y ↔
      ∀ e, e.val.toLeft.card ≤ k → x e = y e := by
  constructor
  · intro h e he
    have hd := congrArg (decodeInternalizedFace e he) h
    simpa only [decodeInternalizedFace_internalize] using hd
  · exact internalize_congr c0

end SingletonTransfer.Structure.ExchangeableArray
