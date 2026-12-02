module

public import SingletonTransfer.Ramsey.PartiteStructures
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fintype.Sigma

/-!
# Actual faces of partite structures

Transversal tuples embed into the ordinary face type on the disjoint union
of all parts. Extending a partite relation by the uncolored value gives an
actual partial face coloring. Strong partite embeddings preserve this whole
coloring, including nontransversal faces.
-/

@[expose] public section

namespace SingletonTransfer.Partite

universe u v w z

variable {d : ℕ} {I : Type u} {V : I → Type v} {W : I → Type w}

def tupleVertexEmbedding (s : Face d I) (x : Tuple V s) : s.val ↪ (Σ i, V i) where
  toFun i := ⟨i.val, x i⟩
  inj' := fun _ _ h => Subtype.ext (congrArg Sigma.fst h)

/-- A transversal tuple as an actual unordered face of the whole vertex set. -/
def tupleFace (s : Face d I) (x : Tuple V s) : Face d (Σ i, V i) :=
  ⟨Finset.univ.map (tupleVertexEmbedding s x), by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe, s.property]⟩

theorem mem_tupleFace_iff (s : Face d I) (x : Tuple V s) (v : Σ i, V i) :
    v ∈ (tupleFace s x).val ↔ ∃ i : s.val, (⟨i.val, x i⟩ : Σ i, V i) = v := by
  simp only [tupleFace, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

@[simp] theorem tupleFace_image_fst [DecidableEq I] (s : Face d I) (x : Tuple V s) :
    (tupleFace s x).val.image Sigma.fst = s.val := by
  ext i
  constructor
  · intro hi
    obtain ⟨v, hv, hvi⟩ := Finset.mem_image.mp hi
    obtain ⟨j, rfl⟩ := (mem_tupleFace_iff s x v).mp hv
    change j.val = i at hvi
    exact hvi ▸ j.property
  · intro hi
    exact Finset.mem_image.mpr
      ⟨⟨i, x ⟨i, hi⟩⟩, (mem_tupleFace_iff s x _).mpr ⟨⟨i, hi⟩, rfl⟩, rfl⟩

theorem tupleFace_injective :
    Function.Injective (fun z : Σ s : Face d I, Tuple V s => tupleFace z.1 z.2) := by
  classical
  rintro ⟨s, x⟩ ⟨t, y⟩ h
  change tupleFace s x = tupleFace t y at h
  have hst : s = t := by
    apply Subtype.ext
    simpa only [tupleFace_image_fst] using
      congrArg (fun a : Face d (Σ i, V i) => a.val.image Sigma.fst) h
  subst t
  congr 1
  funext i
  have hm : (⟨i.val, x i⟩ : Σ i, V i) ∈ (tupleFace s x).val :=
    (mem_tupleFace_iff s x _).mpr ⟨i, rfl⟩
  rw [h] at hm
  obtain ⟨j, hj⟩ := (mem_tupleFace_iff s y _).mp hm
  have hji : j = i := Subtype.ext (congrArg Sigma.fst hj)
  subst j
  simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hj.symm

def tupleFaceEmbedding : (Σ s : Face d I, Tuple V s) ↪ Face d (Σ i, V i) :=
  ⟨fun z => tupleFace z.1 z.2, tupleFace_injective⟩

/-- Meeting every part in a prescribed d-set already makes a d-face a
transversal; its exact cardinality rules out any extra vertices. -/
theorem exists_tupleFace_of_part_cover (s : Face d I) (t : Face d (Σ i, V i))
    (hcover : ∀ i : s.val, ∃ v ∈ t.val, v.fst = i.val) :
    ∃ x : Tuple V s, tupleFace s x = t := by
  classical
  have hex (i : s.val) : ∃ y : V i.val, (⟨i.val, y⟩ : Σ i, V i) ∈ t.val := by
    obtain ⟨v, hv, hvi⟩ := hcover i
    refine ⟨hvi ▸ v.snd, ?_⟩
    have heq : v = ⟨i.val, hvi ▸ v.snd⟩ := by
      cases v
      cases hvi
      rfl
    rwa [← heq]
  choose x hx using hex
  refine ⟨x, Subtype.ext ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i, rfl⟩ := (mem_tupleFace_iff s x v).mp hv
    exact hx i
  · rw [t.property, (tupleFace s x).property]

/-- A vertex injection with an injective projection to the parts sends
every source face to an actual transversal over its projected face. -/
theorem exists_tupleFace_of_projection {A : Type z} (f : A ↪ (Σ i, V i))
    (p : A ↪ I) (hf : ∀ a, (f a).fst = p a) (s : Face d A) :
    ∃ x : Tuple V (Face.map p s), tupleFace (Face.map p s) x = Face.map f s := by
  apply exists_tupleFace_of_part_cover
  intro i
  obtain ⟨a, ha, hpa⟩ := Finset.mem_map.mp i.property
  exact ⟨f a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, (hf a).trans hpa⟩

/-- Apply the component embeddings while retaining every base part. -/
def totalMap (f : ∀ i, V i ↪ W i) : (Σ i, V i) ↪ (Σ i, W i) :=
  Function.Embedding.sigmaMap (Function.Embedding.refl I) f

@[simp] theorem totalMap_apply (f : ∀ i, V i ↪ W i) (i : I) (x : V i) :
    totalMap f ⟨i, x⟩ = ⟨i, f i x⟩ := rfl

@[simp] theorem totalMap_fst (f : ∀ i, V i ↪ W i) (v : Σ i, V i) :
    (totalMap f v).fst = v.fst := rfl

/-- Transversal faces commute with componentwise embeddings. -/
theorem tupleFace_map (f : ∀ i, V i ↪ W i) (s : Face d I) (x : Tuple V s) :
    Face.map (totalMap f) (tupleFace s x) = tupleFace s (mapTuple f x) := by
  apply Subtype.ext
  simp only [Face.map_val, tupleFace, Finset.map_map]
  congr 1

theorem exists_tupleFace_preimage (f : ∀ i, V i ↪ W i)
    (s : Face d I) (x : Tuple W s) (t : Face d (Σ i, V i))
    (h : tupleFace s x = Face.map (totalMap f) t) :
    ∃ y : Tuple V s, tupleFace s y = t := by
  apply exists_tupleFace_of_part_cover
  intro i
  have hm : (⟨i.val, x i⟩ : Σ i, W i) ∈ (tupleFace s x).val :=
    (mem_tupleFace_iff s x _).mpr ⟨i, rfl⟩
  rw [h] at hm
  obtain ⟨v, hv, hvEq⟩ := Finset.mem_map.mp hm
  exact ⟨v, hv, congrArg Sigma.fst hvEq⟩

variable {C : Type z}

/-- The actual partial face coloring, with every nontransversal face uncolored. -/
noncomputable def toFaceColouring (P : Structure d I V C) :
    Face d (Σ i, V i) → Option C :=
  Function.extend tupleFaceEmbedding (fun z => P.colour z.1 z.2) (fun _ => none)

@[simp] theorem toFaceColouring_tupleFace (P : Structure d I V C)
    (s : Face d I) (x : Tuple V s) :
    toFaceColouring P (tupleFace s x) = P.colour s x :=
  tupleFaceEmbedding.injective.extend_apply _ _ ⟨s, x⟩

theorem toFaceColouring_eq_none (P : Structure d I V C) (t : Face d (Σ i, V i))
    (h : ¬ ∃ s x, tupleFace s x = t) : toFaceColouring P t = none := by
  apply Function.extend_apply'
  simpa only [Sigma.exists, tupleFaceEmbedding, Function.Embedding.coeFn_mk] using h

/-- Restrict an actual face coloring to its transversal faces. -/
def ofFaceColouring (B : Face d (Σ i, V i) → Option C) : Structure d I V C where
  colour s x := B (tupleFace s x)

theorem toFaceColouring_ofFaceColouring_of_projection {A : Type*}
    (B : Face d (Σ i, V i) → Option C) (f : A ↪ (Σ i, V i)) (p : A ↪ I)
    (hf : ∀ a, (f a).fst = p a) (s : Face d A) :
    toFaceColouring (ofFaceColouring B) (Face.map f s) = B (Face.map f s) := by
  obtain ⟨x, hx⟩ := exists_tupleFace_of_projection f p hf s
  rw [← hx, toFaceColouring_tupleFace]
  rfl

/-- Strong partite embeddings preserve the full actual partial coloring. -/
theorem Embedding.map_faceColour {P : Structure d I V C} {Q : Structure d I W C}
    (e : Embedding P Q) (t : Face d (Σ i, V i)) :
    toFaceColouring Q (Face.map (totalMap e.maps) t) = toFaceColouring P t := by
  classical
  by_cases ht : ∃ s x, tupleFace s x = t
  · obtain ⟨s, x, rfl⟩ := ht
    rw [tupleFace_map, toFaceColouring_tupleFace, toFaceColouring_tupleFace]
    exact e.map_colour s x
  · rw [toFaceColouring_eq_none P t ht]
    apply toFaceColouring_eq_none
    rintro ⟨s, x, hx⟩
    obtain ⟨y, hy⟩ := exists_tupleFace_preimage e.maps s x t hx
    exact ht ⟨s, y, hy⟩

end SingletonTransfer.Partite
