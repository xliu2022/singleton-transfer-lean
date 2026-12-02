module

public import SingletonTransfer.Regularity.ComplexDomains
public import Mathlib.Logic.Equiv.Basic

/-!
# Pulling actual relations back along locally injective type maps

A type map may identify distinct pattern vertices globally. On every face
where it is injective, assignments and their lower domains are nevertheless
carried by exact finite bijections. This is the form needed for doubled
complexes, whose two copies share the vertices of one face.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w

attribute [local instance] Classical.propDecidable

namespace LocalVertices

variable {I : Type u} {J : Type w} [DecidableEq I]
  {V : I → Type v}

/-- Precompose an assignment on the image of an index face. -/
def pull (f : J → I) (X : Finset J) (a : LocalVertices V (X.image f)) :
    LocalVertices (fun j => V (f j)) X :=
  fun j => a ⟨f j.val, Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩⟩

@[simp] theorem pull_apply (f : J → I) (X : Finset J)
    (a : LocalVertices V (X.image f)) (j : X) :
    pull f X a j = a ⟨f j.val, Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩⟩ := rfl

/-- An image assignment is determined by all its precomposed coordinates. -/
theorem pull_injective (f : J → I) (X : Finset J) :
    Function.Injective (pull (V := V) f X) := by
  intro a b hab
  funext i
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp i.property
  cases i with
  | mk i hi =>
    dsimp at he ⊢
    subst i
    exact congrFun hab ⟨j, hj⟩

/-- The actual face and its image are equivalent when the type map is
injective on that face. -/
def indexImageEquiv (f : J → I) (X : Finset J) (hf : Set.InjOn f (↑X : Set J)) :
    X ≃ X.image f :=
  Equiv.ofBijective
    (fun j => ⟨f j.val, Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩⟩)
    ⟨by
      intro a b hab
      exact Subtype.ext (hf a.property b.property (congrArg Subtype.val hab)),
    by
      intro i
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp i.property
      exact ⟨⟨j, hj⟩, Subtype.ext he⟩⟩

/-- The local assignment bijection, with precomposition as its forward map. -/
def pullEquiv (f : J → I) (X : Finset J) (hf : Set.InjOn f (↑X : Set J)) :
    LocalVertices V (X.image f) ≃ LocalVertices (fun j => V (f j)) X :=
  (Equiv.piCongrLeft (fun i : X.image f => V i.val) (indexImageEquiv f X hf)).symm

@[simp] theorem pullEquiv_apply (f : J → I) (X : Finset J)
    (hf : Set.InjOn f (↑X : Set J)) (a : LocalVertices V (X.image f)) :
    pullEquiv f X hf a = pull f X a := rfl

theorem pull_surjective (f : J → I) (X : Finset J)
    (hf : Set.InjOn f (↑X : Set J)) : Function.Surjective (pull (V := V) f X) :=
  (pullEquiv (V := V) f X hf).surjective

/-- Pulling assignments commutes with restriction to an actual subface. -/
theorem restrict_pull (f : J → I) {X Y : Finset J} (hYX : Y ⊆ X)
    (a : LocalVertices V (X.image f)) :
    restrict hYX (pull f X a) =
      pull f Y (restrict (Finset.image_subset_image hYX) a) := rfl

/-- The portion of a source face lying over a target index set. -/
def preimageWithin (f : J → I) (X : Finset J) (Y : Finset I) : Finset J :=
  X.filter fun j => f j ∈ Y

@[simp] theorem mem_preimageWithin (f : J → I) (X : Finset J) (Y : Finset I)
    (j : J) : j ∈ preimageWithin f X Y ↔ j ∈ X ∧ f j ∈ Y := by
  simp [preimageWithin]

theorem preimageWithin_subset (f : J → I) (X : Finset J) (Y : Finset I) :
    preimageWithin f X Y ⊆ X := Finset.filter_subset _ _

theorem image_preimageWithin (f : J → I) (X : Finset J) {Y : Finset I}
    (hY : Y ⊆ X.image f) : (preimageWithin f X Y).image f = Y := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact ((mem_preimageWithin f X Y j).mp hj).2
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hY hi)
    exact Finset.mem_image.mpr ⟨j, (mem_preimageWithin f X Y j).mpr ⟨hj, hi⟩, rfl⟩

theorem preimageWithin_image (f : J → I) (X : Finset J)
    (hf : Set.InjOn f (↑X : Set J)) {Y : Finset J} (hY : Y ⊆ X) :
    preimageWithin f X (Y.image f) = Y := by
  ext j
  rw [mem_preimageWithin]
  constructor
  · rintro ⟨hj, hjf⟩
    obtain ⟨j', hj', he⟩ := Finset.mem_image.mp hjf
    exact (hf (hY hj') hj he) ▸ hj'
  · intro hj
    exact ⟨hY hj, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩

/-- Read a global assignment along a section of the type map. -/
def alongSection (f : J → I) (g : I → J) (hfg : ∀ i, f (g i) = i)
    (a : ∀ j, V (f j)) : ∀ i, V i :=
  fun i => hfg i ▸ a (g i)

omit [DecidableEq I] in
theorem alongSection_heq (f : J → I) (g : I → J) (hfg : ∀ i, f (g i) = i)
    (a : ∀ j, V (f j)) (i : I) : HEq (alongSection f g hfg a i) (a (g i)) :=
  eqRec_heq (hfg i) (a (g i))

variable [DecidableEq J]

/-- On a section face the pulled restriction is the original restriction. -/
theorem pull_globalRestrict_alongSection (f : J → I) (g : I → J)
    (hfg : ∀ i, f (g i) = i) (X : Finset I) (a : ∀ j, V (f j)) :
    pull f (X.image g)
      (globalRestrict (alongSection f g hfg a) ((X.image g).image f)) =
        globalRestrict a (X.image g) := by
  funext j
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp j.property
  change alongSection f g hfg a (f j.val) = a j.val
  have hj : j.val = g i := he.symm
  rw [hj]
  apply eq_of_heq
  exact (congr_arg_heq (alongSection f g hfg a) (hfg i)).trans
    (alongSection_heq f g hfg a i)

end LocalVertices

namespace PartiteComplex

open LocalVertices

variable {I : Type u} {J : Type w} [DecidableEq I] [DecidableEq J]
  {V : I → Type v} [∀ i, Fintype (V i)]

/-- Pull every actual relation back to the corresponding pattern face.
The image definition also makes sense on noninjective faces. -/
def pullbackRelations (f : J → I) (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (X : Finset J) : Finset (LocalVertices (fun j => V (f j)) X) :=
  (R (X.image f)).image (pull f X)

omit [∀ i, Fintype (V i)] [DecidableEq J] in
@[simp] theorem mem_pullbackRelations_pull (f : J → I)
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (X : Finset J)
    (a : LocalVertices V (X.image f)) :
    pull f X a ∈ pullbackRelations f R X ↔ a ∈ R (X.image f) := by
  simp only [pullbackRelations, Finset.mem_image, (pull_injective f X).eq_iff,
    exists_eq_right]

omit [∀ i, Fintype (V i)] [DecidableEq J] in
theorem card_pullbackRelations (f : J → I)
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (X : Finset J) :
    (pullbackRelations f R X).card = (R (X.image f)).card :=
  Finset.card_image_of_injective _ (pull_injective f X)

/-- Exact membership in the lower domain under a locally injective type map. -/
theorem pull_mem_lowerDomain_iff (f : J → I)
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (X : Finset J)
    (hf : Set.InjOn f (↑X : Set J)) (a : LocalVertices V (X.image f)) :
    pull f X a ∈ lowerDomain (pullbackRelations f R) X ↔
      a ∈ lowerDomain R (X.image f) := by
  have hcard : (X.image f).card = X.card := Finset.card_image_of_injOn hf
  constructor
  · intro ha
    rw [mem_lowerDomain] at ha ⊢
    intro Y hYX hY hlt
    let Z := preimageWithin f X Y
    have hZX : Z ⊆ X := preimageWithin_subset f X Y
    have himg : Z.image f = Y := image_preimageWithin f X hYX
    have hZcard : Z.card = Y.card := by
      rw [← himg, Finset.card_image_of_injOn (hf.mono hZX)]
    have hz := ha Z hZX (by omega) (by omega)
    rw [restrict_pull, mem_pullbackRelations_pull] at hz
    have hcongr : ∀ (W : Finset I) (hW : W ⊆ X.image f), W = Y →
        (restrict hW a ∈ R W ↔ restrict hYX a ∈ R Y) := by
      intro W hW he
      subst W
      rfl
    exact (hcongr _ _ himg).mp hz
  · intro ha
    rw [mem_lowerDomain] at ha ⊢
    intro Y hYX hY hlt
    rw [restrict_pull, mem_pullbackRelations_pull]
    have hYcard : (Y.image f).card = Y.card :=
      Finset.card_image_of_injOn (hf.mono hYX)
    exact ha (Y.image f) (Finset.image_subset_image hYX) (by omega) (by omega)

/-- The actual lower domain is the exact image of the original lower domain. -/
theorem lowerDomain_pullbackRelations (f : J → I)
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (X : Finset J)
    (hf : Set.InjOn f (↑X : Set J)) :
    lowerDomain (pullbackRelations f R) X =
      (lowerDomain R (X.image f)).image (pull f X) := by
  ext b
  obtain ⟨a, rfl⟩ := pull_surjective (V := V) f X hf b
  rw [pull_mem_lowerDomain_iff f R X hf]
  simp only [Finset.mem_image, (pull_injective f X).eq_iff, exists_eq_right]

theorem card_lowerDomain_pullbackRelations (f : J → I)
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (X : Finset J)
    (hf : Set.InjOn f (↑X : Set J)) :
    (lowerDomain (pullbackRelations f R) X).card = (lowerDomain R (X.image f)).card := by
  rw [lowerDomain_pullbackRelations f R X hf]
  exact Finset.card_image_of_injective _ (pull_injective f X)

omit [∀ i, Fintype (V i)] in
/-- A relation on an embedded section is read from the corresponding
original face, retaining every actual coordinate. -/
theorem globalRestrict_mem_pullbackRelations_section (f : J → I) (g : I → J)
    (hfg : ∀ i, f (g i) = i)
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (X : Finset I) (a : ∀ j, V (f j)) :
    globalRestrict a (X.image g) ∈ pullbackRelations f R (X.image g) ↔
      globalRestrict (alongSection f g hfg a) X ∈ R X := by
  rw [← pull_globalRestrict_alongSection f g hfg X a, mem_pullbackRelations_pull]
  have himg : (X.image g).image f = X := by
    rw [Finset.image_image]
    have hcomp : f ∘ g = id := funext hfg
    rw [hcomp, Finset.image_id]
  have hcongr : ∀ Y : Finset I, Y = X →
      (globalRestrict (alongSection f g hfg a) Y ∈ R Y ↔
        globalRestrict (alongSection f g hfg a) X ∈ R X) := by
    intro Y he
    subst Y
    rfl
  exact hcongr _ himg

end PartiteComplex
end SingletonTransfer.Regularity
