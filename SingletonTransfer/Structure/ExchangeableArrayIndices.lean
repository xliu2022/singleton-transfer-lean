module

public import SingletonTransfer.Structure.FiniteFreshPermutation
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Actual face-indexed arrays, measurable relabeling, and local auxiliary indices

Coordinates are all finite vertex subsets of cardinality at most k, including
the empty coordinate. The common color space is arbitrary. Exchangeability
is an invariance predicate on an actual measure; being a probability measure
remains a separate standard instance.

Finite collections of coordinates other than a protected face can be moved
into its auxiliary-coordinate region by the proved finite fresh involution.
No conditional-expectation or representation assertion is assumed here.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory

universe u v w z

/-- Every face of rank at most k, with no ordering of its vertices. -/
abbrev Face (k : ℕ) (V : Type u) := {e : Finset V // e.card ≤ k}

/-- An actual common-color array indexed by all faces of rank at most k. -/
abbrev Array (k : ℕ) (V : Type u) (C : Type v) := Face k V → C

variable {k : ℕ} {U : Type u} {V : Type v} {W : Type w} {C : Type z}

/-- Vertex embeddings act on actual unordered finite faces. -/
def mapFace [DecidableEq W] (f : V ↪ W) : Face k V ↪ Face k W where
  toFun e := ⟨e.val.image f, by simpa only [Finset.card_image_of_injective _ f.injective] using e.property⟩
  inj' := by
    intro e d h
    apply Subtype.ext
    exact Finset.image_injective f.injective (congrArg Subtype.val h)

@[simp] theorem mapFace_val [DecidableEq W] (f : V ↪ W) (e : Face k V) :
    (mapFace f e).val = e.val.image f := rfl

@[simp] theorem mapFace_card [DecidableEq W] (f : V ↪ W) (e : Face k V) :
    (mapFace f e).val.card = e.val.card := Finset.card_image_of_injective _ f.injective

@[simp] theorem mapFace_refl [DecidableEq V] (e : Face k V) :
    mapFace (Function.Embedding.refl V) e = e := by
  apply Subtype.ext
  change e.val.image id = e.val
  exact Finset.image_id

theorem mapFace_comp [DecidableEq V] [DecidableEq W]
    (f : U ↪ V) (g : V ↪ W) (e : Face k U) :
    mapFace (f.trans g) e = mapFace g (mapFace f e) := by
  apply Subtype.ext
  simp only [mapFace_val, Finset.image_image]
  rfl

/-- A vertex equivalence gives a genuine equivalence of face index sets. -/
def faceEquiv [DecidableEq V] [DecidableEq W] (p : V ≃ W) : Face k V ≃ Face k W where
  toFun := mapFace p.toEmbedding
  invFun := mapFace p.symm.toEmbedding
  left_inv e := by
    apply Subtype.ext
    simp [mapFace_val, Finset.image_image, Function.comp_def]
  right_inv e := by
    apply Subtype.ext
    simp [mapFace_val, Finset.image_image, Function.comp_def]

@[simp] theorem faceEquiv_apply [DecidableEq V] [DecidableEq W]
    (p : V ≃ W) (e : Face k V) : faceEquiv p e = mapFace p.toEmbedding e := rfl

@[simp] theorem faceEquiv_symm_apply [DecidableEq V] [DecidableEq W]
    (p : V ≃ W) (e : Face k W) : (faceEquiv p).symm e = mapFace p.symm.toEmbedding e := rfl

@[simp] theorem faceEquiv_symm [DecidableEq V] [DecidableEq W] (p : V ≃ W) :
    (faceEquiv (k := k) p).symm = faceEquiv p.symm := by
  ext e
  rfl

/-- Relabeling is the pullback of coordinate indices along a vertex embedding. -/
def relabel [DecidableEq W] (f : V ↪ W) (x : Array k W C) : Array k V C :=
  fun e => x (mapFace f e)

@[simp] theorem relabel_apply [DecidableEq W] (f : V ↪ W) (x : Array k W C) (e : Face k V) :
    relabel f x e = x (mapFace f e) := rfl

@[simp] theorem relabel_refl [DecidableEq V] (x : Array k V C) :
    relabel (Function.Embedding.refl V) x = x := by
  funext e
  simp

/-- The order of array pullbacks is the reverse of the vertex maps. -/
theorem relabel_comp [DecidableEq V] [DecidableEq W]
    (f : U ↪ V) (g : V ↪ W) (x : Array k W C) :
    relabel (f.trans g) x = relabel f (relabel g x) := by
  funext e
  simp only [relabel_apply, mapFace_comp]

theorem measurable_relabel [DecidableEq W] [MeasurableSpace C] (f : V ↪ W) :
    Measurable (relabel (k := k) (C := C) f) :=
  .of_eval fun _ => measurable_pi_apply _

/-- The inverse pullback is explicitly the pullback along the inverse vertex map. -/
def relabelEquiv [DecidableEq V] [DecidableEq W] (p : V ≃ W) :
    Array k W C ≃ Array k V C where
  toFun := relabel p.toEmbedding
  invFun := relabel p.symm.toEmbedding
  left_inv x := by
    funext e
    change x (faceEquiv p (faceEquiv p.symm e)) = x e
    rw [← faceEquiv_symm, (faceEquiv p).apply_symm_apply]
  right_inv x := by
    funext e
    change x (faceEquiv p.symm (faceEquiv p e)) = x e
    rw [← faceEquiv_symm, (faceEquiv p).symm_apply_apply]

@[simp] theorem relabelEquiv_apply [DecidableEq V] [DecidableEq W]
    (p : V ≃ W) (x : Array k W C) : relabelEquiv p x = relabel p.toEmbedding x := rfl

@[simp] theorem relabelEquiv_symm_apply [DecidableEq V] [DecidableEq W]
    (p : V ≃ W) (x : Array k V C) :
    (relabelEquiv p).symm x = relabel p.symm.toEmbedding x := rfl

/-- Actual measurable equivalence of product array spaces under vertex relabeling. -/
def relabelMeasurableEquiv [DecidableEq V] [DecidableEq W] [MeasurableSpace C]
    (p : V ≃ W) : Array k W C ≃ᵐ Array k V C where
  toEquiv := relabelEquiv p
  measurable_toFun := measurable_relabel p.toEmbedding
  measurable_invFun := measurable_relabel p.symm.toEmbedding

@[simp] theorem relabelMeasurableEquiv_apply [DecidableEq V] [DecidableEq W]
    [MeasurableSpace C] (p : V ≃ W) (x : Array k W C) :
    relabelMeasurableEquiv p x = relabel p.toEmbedding x := rfl

@[simp] theorem relabelMeasurableEquiv_symm_apply [DecidableEq V] [DecidableEq W]
    [MeasurableSpace C] (p : V ≃ W) (x : Array k V C) :
    (relabelMeasurableEquiv p).symm x = relabel p.symm.toEmbedding x := rfl

@[simp] theorem relabelMeasurableEquiv_symm [DecidableEq V] [DecidableEq W]
    [MeasurableSpace C] (p : V ≃ W) :
    (relabelMeasurableEquiv (k := k) (C := C) p).symm = relabelMeasurableEquiv p.symm := by
  ext x e
  rfl

/-- Exchangeability of an actual measure. Probability is a separate standard instance. -/
def IsExchangeable [DecidableEq V] [MeasurableSpace C] (μ : Measure (Array k V C)) : Prop :=
  ∀ g : Equiv.Perm V, μ.map (relabel g.toEmbedding) = μ

theorem IsExchangeable.measurePreserving_relabel [DecidableEq V] [MeasurableSpace C]
    {μ : Measure (Array k V C)} (hμ : IsExchangeable μ) (g : Equiv.Perm V) :
    MeasurePreserving (relabel (k := k) (C := C) g.toEmbedding) μ μ :=
  ⟨measurable_relabel g.toEmbedding, hμ g⟩

/-- All coordinates except the protected face. -/
def others (e : Face k V) : Set (Face k V) := {f | f ≠ e}

/-- The actual auxiliary-coordinate region around a protected face. -/
def localFaces (e : Face k V) (A : Set V) : Set (Face k V) :=
  {f | (f.val : Set V) ⊆ (e.val : Set V) ∪ A ∧ f ≠ e}

@[simp] theorem mem_others (e f : Face k V) : f ∈ others e ↔ f ≠ e := Iff.rfl

@[simp] theorem mem_localFaces (e f : Face k V) (A : Set V) :
    f ∈ localFaces e A ↔ (f.val : Set V) ⊆ (e.val : Set V) ∪ A ∧ f ≠ e := Iff.rfl

theorem localFaces_subset_others (e : Face k V) (A : Set V) : localFaces e A ⊆ others e :=
  fun _ h => h.2

theorem mapFace_eq_of_fixed [DecidableEq V] (g : Equiv.Perm V) (e : Face k V)
    (hfix : ∀ x ∈ e.val, g x = x) : mapFace g.toEmbedding e = e := by
  apply Subtype.ext
  exact finiteFresh_image_eq_self g e.val hfix

theorem mapFace_ne_of_fixed [DecidableEq V] (g : Equiv.Perm V) (e f : Face k V)
    (hfix : ∀ x ∈ e.val, g x = x) (hne : f ≠ e) : mapFace g.toEmbedding f ≠ e := by
  intro h
  exact finiteFresh_image_ne g e.val f.val hfix
    (fun he => hne (Subtype.ext he)) (congrArg Subtype.val h)

/-- Any finite group of other coordinates can actually be localized in an
infinite auxiliary set. The protected face may have any rank at most k. -/
theorem exists_localizingPermutation [DecidableEq V] (e : Face k V)
    (A : Set V) (hA : A.Infinite) (J : Finset (Face k V))
    (hJ : ∀ f ∈ J, f ≠ e) :
    ∃ g : Equiv.Perm V, Function.Involutive g ∧ {x | g x ≠ x}.Finite ∧
      (∀ x ∈ e.val, g x = x) ∧ mapFace g.toEmbedding e = e ∧
      ∀ f ∈ J, mapFace g.toEmbedding f ∈ localFaces e A := by
  obtain ⟨g, hinv, hfinite, hfix, _, hfaces⟩ :=
    exists_finiteFreshPermutation_for_faces A hA e.val (J.image Subtype.val)
  refine ⟨g, hinv, hfinite, hfix, mapFace_eq_of_fixed g e hfix, ?_⟩
  intro f hf
  have h := hfaces f.val (Finset.mem_image.mpr ⟨f, hf, rfl⟩)
  refine ⟨h.1, ?_⟩
  intro he
  exact h.2.1 (fun hv => hJ f hf (Subtype.ext hv)) (congrArg Subtype.val he)

/-- The subtype-indexed version is convenient for finite cylinders in the
sigma algebra generated by all coordinates except e. -/
theorem exists_localizingPermutation_subtype [DecidableEq V] (e : Face k V)
    (A : Set V) (hA : A.Infinite) (J : Finset (others e)) :
    ∃ g : Equiv.Perm V, Function.Involutive g ∧ {x | g x ≠ x}.Finite ∧
      (∀ x ∈ e.val, g x = x) ∧ mapFace g.toEmbedding e = e ∧
      ∀ f ∈ J, mapFace g.toEmbedding f.val ∈ localFaces e A := by
  have hJ : ∀ f ∈ J.image Subtype.val, f ≠ e := by
    intro f hf
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hf
    exact a.property
  obtain ⟨g, hinv, hfinite, hfix, he, hlocal⟩ :=
    exists_localizingPermutation e A hA (J.image Subtype.val) hJ
  exact ⟨g, hinv, hfinite, hfix, he,
    fun f hf => hlocal f.val (Finset.mem_image.mpr ⟨f, hf, rfl⟩)⟩

end SingletonTransfer.Structure.ExchangeableArray
