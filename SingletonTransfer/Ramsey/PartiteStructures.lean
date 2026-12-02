module

public import SingletonTransfer.Hypergraph.Faces
public import Mathlib.Tactic.Push

/-!
# Partial colourings on finite partite vertex sets

A face chooses one vertex in each of a prescribed set of parts. Strong
partite embeddings preserve every colour, including the absence of a colour.
The free attachment construction keeps the projection onto parts explicit.
-/

@[expose] public section

namespace SingletonTransfer.Partite

universe u v w z
variable {d : ℕ} {I : Type u} {C : Type v}

abbrev Tuple (V : I → Type w) (s : Face d I) := ∀ i : s.val, V i.val

structure Structure (d : ℕ) (I : Type u) (V : I → Type w) (C : Type v) where
  colour : ∀ s : Face d I, Tuple V s → Option C

def mapTuple {V : I → Type w} {W : I → Type z}
    (f : ∀ i, V i ↪ W i) {s : Face d I} (x : Tuple V s) : Tuple W s :=
  fun i => f i.val (x i)

structure Embedding {V : I → Type w} {W : I → Type z}
    (P : Structure d I V C) (Q : Structure d I W C) where
  maps : ∀ i, V i ↪ W i
  map_colour : ∀ s x, Q.colour s (mapTuple maps x) = P.colour s x

namespace Embedding

variable {V : I → Type w} {W : I → Type z}

def refl (P : Structure d I V C) : Embedding P P where
  maps := fun _ => Function.Embedding.refl _
  map_colour := fun _ _ => rfl

def comp {U : I → Type*} {P : Structure d I V C} {Q : Structure d I W C}
    {R : Structure d I U C} (g : Embedding Q R) (f : Embedding P Q) : Embedding P R where
  maps := fun i => (f.maps i).trans (g.maps i)
  map_colour := by
    intro s x
    exact (g.map_colour s (mapTuple f.maps x)).trans (f.map_colour s x)

@[simp] theorem comp_maps {U : I → Type*} {P : Structure d I V C}
    {Q : Structure d I W C} {R : Structure d I U C}
    (g : Embedding Q R) (f : Embedding P Q) (i : I) (x : V i) :
    (g.comp f).maps i x = g.maps i (f.maps i x) := rfl

end Embedding

section Amalgam

variable [DecidableEq I] {V W : I → Type w}
    (P : Structure d I V C) (S : Face d I) (D : Tuple W S → Option C)

/-- All strong embeddings of the selected face relation into its extension. -/
abbrev LocalEmbedding :=
  {e : ∀ i : S.val, V i.val ↪ W i.val //
    ∀ x : Tuple V S, D (fun i => e i (x i)) = P.colour S x}

/-- Shared extension vertices and private copies of every old vertex. -/
abbrev Attach (i : I) := W i ⊕ (LocalEmbedding P S D × V i)

def attachMap (e : LocalEmbedding P S D) (i : I) : V i ↪ Attach P S D i where
  toFun x := if hi : i ∈ S.val then Sum.inl (e.val ⟨i, hi⟩ x) else Sum.inr (e, x)
  inj' := by
    intro x y hxy
    by_cases hi : i ∈ S.val
    · simp only [dite_eq_left hi, Sum.inl.injEq] at hxy
      exact (e.val ⟨i, hi⟩).injective hxy
    · simpa only [dite_eq_right hi, Sum.inr.injEq, Prod.mk.injEq, true_and] using hxy

@[simp] theorem attachMap_inside (e : LocalEmbedding P S D) (i : S.val) (x : V i.val) :
    attachMap P S D e i.val x = Sum.inl (e.val i x) := by
  simp only [attachMap, Function.Embedding.coeFn_mk, dite_eq_left i.property]

@[simp] theorem attachMap_outside (e : LocalEmbedding P S D) (i : I)
    (hi : i ∉ S.val) (x : V i) :
    attachMap P S D e i x = Sum.inr (e, x) := by
  simp only [attachMap, Function.Embedding.coeFn_mk, dite_eq_right hi]

private theorem exists_outside {s : Face d I} (hs : s ≠ S) :
    ∃ i : s.val, i.val ∉ S.val := by
  by_contra h
  push Not at h
  apply hs
  apply Subtype.ext
  exact Finset.eq_of_subset_of_card_le (fun i hi => h ⟨i, hi⟩)
    (by rw [s.property, S.property])

/-- A private vertex records which attached copy contains a face outside S. -/
theorem attach_index_eq {s : Face d I} (hs : s ≠ S)
    {e f : LocalEmbedding P S D} {x y : Tuple V s}
    (h : mapTuple (attachMap P S D e) x = mapTuple (attachMap P S D f) y) : e = f := by
  obtain ⟨i, hi⟩ := exists_outside S hs
  have heq := congrFun h i
  change attachMap P S D e i.val (x i) = attachMap P S D f i.val (y i) at heq
  rw [attachMap_outside _ _ _ _ _ hi, attachMap_outside _ _ _ _ _ hi] at heq
  exact congrArg Prod.fst (Sum.inr.inj heq)

theorem attach_tuple_eq {s : Face d I} {e : LocalEmbedding P S D} {x y : Tuple V s}
    (h : mapTuple (attachMap P S D e) x = mapTuple (attachMap P S D e) y) : x = y := by
  funext i
  exact (attachMap P S D e i.val).injective (congrFun h i)

noncomputable def pastedColour (s : Face d I) (u : Tuple (Attach P S D) s) : Option C := by
  classical
  exact if h : ∃ e : LocalEmbedding P S D, ∃ x : Tuple V s,
      mapTuple (attachMap P S D e) x = u then
    P.colour s h.choose_spec.choose
  else none

theorem pastedColour_on_copy {s : Face d I} (hs : s ≠ S)
    (e : LocalEmbedding P S D) (x : Tuple V s) :
    pastedColour P S D s (mapTuple (attachMap P S D e) x) = P.colour s x := by
  classical
  let hex : ∃ f : LocalEmbedding P S D, ∃ y : Tuple V s,
      mapTuple (attachMap P S D f) y = mapTuple (attachMap P S D e) x := ⟨e, x, rfl⟩
  rw [pastedColour, dite_eq_left hex]
  have hidx : hex.choose = e := attach_index_eq P S D hs hex.choose_spec.choose_spec
  have heq : hex.choose_spec.choose = x := by
    apply attach_tuple_eq P S D (e := e)
    simpa only [hidx] using hex.choose_spec.choose_spec
  rw [heq]

noncomputable def sharedColour (u : Tuple (Attach P S D) S) : Option C := by
  classical
  exact if h : ∃ x : Tuple W S, (fun i => Sum.inl (x i)) = u then D h.choose else none

omit [DecidableEq I] in
theorem sharedColour_inl (x : Tuple W S) :
    sharedColour P S D (fun i => Sum.inl (x i)) = D x := by
  classical
  let hex : ∃ y : Tuple W S, (fun i => Sum.inl (y i)) =
      (fun i => (Sum.inl (x i) : Attach P S D i.val)) := ⟨x, rfl⟩
  rw [sharedColour, dite_eq_left hex]
  congr 1
  funext i
  exact Sum.inl.inj (congrFun hex.choose_spec i)

/-- Free attachment of all old structures over their strong local embeddings. -/
noncomputable def amalgam : Structure d I (Attach P S D) C where
  colour s u := if hs : s = S then
    (by subst s; exact sharedColour P S D u)
    else pastedColour P S D s u

@[simp] theorem amalgam_colour_selected (u : Tuple (Attach P S D) S) :
    (amalgam P S D).colour S u = sharedColour P S D u := by
  classical
  simp [amalgam]

theorem amalgam_colour_other {s : Face d I} (hs : s ≠ S)
    (u : Tuple (Attach P S D) s) :
    (amalgam P S D).colour s u = pastedColour P S D s u := by
  classical
  simp only [amalgam, dite_eq_right hs]

/-- Every permitted local embedding extends to a strong embedding of the
whole structure, with private vertices preserving the rest of its data. -/
noncomputable def attachEmbedding (e : LocalEmbedding P S D) :
    Embedding P (amalgam P S D) where
  maps := attachMap P S D e
  map_colour s x := by
    classical
    by_cases hs : s = S
    · subst s
      rw [amalgam_colour_selected]
      have hx : mapTuple (attachMap P S D e) x = (fun i => Sum.inl (e.val i (x i))) := by
        funext i
        exact attachMap_inside P S D e i (x i)
      rw [hx, sharedColour_inl]
      exact e.property x
    · rw [amalgam_colour_other _ _ _ hs]
      exact pastedColour_on_copy P S D hs e x

end Amalgam

end SingletonTransfer.Partite

