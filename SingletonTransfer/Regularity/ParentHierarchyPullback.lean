module

public import SingletonTransfer.Regularity.ParentFaceAssignments
public import SingletonTransfer.Regularity.VertexClassLabeling

/-!
# One actual hierarchy on child classes with repeated parent types

Every selected child face receives a label. On a face with distinct parent
types this is the old label of its actual embedded parent assignment. On a
face with repeated parents it is an explicitly supplied default label.
Thus the definition gives one coherent hierarchy on all child classes,
without assuming the parent map is globally injective. Profile relations
on crossing faces agree exactly with the old relations in the actual box.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]
  {V : I → Type w} {W : J → Type z}
  {s : ℕ} {a b : ℕ → ℕ}

/-- The parent image of a selected crossing child face is again selected. -/
def parentFace (τ : J → I) (X : ↥(completeFaces (I := J) s))
    (hX : Set.InjOn τ (↑X.val : Set J)) : ↥(completeFaces (I := I) s) :=
  ⟨X.val.image τ, by
    apply (mem_completeFaces s _).mpr
    rw [Finset.card_image_of_injOn hX]
    exact (mem_completeFaces s X.val).mp X.property⟩

@[simp] theorem parentFace_val (τ : J → I) (X : ↥(completeFaces (I := J) s))
    (hX : Set.InjOn τ (↑X.val : Set J)) :
    (parentFace τ X hX).val = X.val.image τ := rfl

/-- Lift one old complete profile, assigning explicit values on collision faces. -/
def parentProfile (τ : J → I) (d : Profile J s a) (p : Profile I s a) : Profile J s a :=
  fun X => if hX : Set.InjOn τ (↑X.val : Set J) then
    Fin.cast (congrArg a (Finset.card_image_of_injOn hX)) (p (parentFace τ X hX))
  else d X

/-- Pull back every crossing label and complete the collision labels by a fixed profile. -/
def Labeling.parentPullback (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d : Profile J s a) : Labeling W s a where
  label X x := if hX : Set.InjOn τ (↑X.val : Set J) then
    Fin.cast (congrArg a (Finset.card_image_of_injOn hX))
      (P.label (parentFace τ X hX) (parentEmbedding τ ι X.val hX x))
  else d X

/-- A crossing face reads exactly one actual parent label. -/
theorem label_parentPullback_crossing (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d : Profile J s a)
    (X : ↥(completeFaces (I := J) s)) (hX : Set.InjOn τ (↑X.val : Set J))
    (x : LocalVertices W X.val) :
    (P.parentPullback τ ι d).label X x =
      Fin.cast (congrArg a (Finset.card_image_of_injOn hX))
        (P.label (parentFace τ X hX) (parentEmbedding τ ι X.val hX x)) := by
  simp only [Labeling.parentPullback, dite_eq_left hX]

/-- Collision faces are present in the hierarchy, with their prescribed constant label. -/
theorem label_parentPullback_collision (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d : Profile J s a)
    (X : ↥(completeFaces (I := J) s)) (hX : ¬ Set.InjOn τ (↑X.val : Set J))
    (x : LocalVertices W X.val) : (P.parentPullback τ ι d).label X x = d X := by
  simp only [Labeling.parentPullback, dite_eq_right hX]

/-- On a crossing selected face, profile membership is the actual old-label equality. -/
theorem label_parentPullback_eq_parentProfile_iff (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d : Profile J s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := J) s)) (hX : Set.InjOn τ (↑X.val : Set J))
    (x : LocalVertices W X.val) :
    (P.parentPullback τ ι d).label X x = parentProfile τ d p X ↔
      P.label (parentFace τ X hX) (parentEmbedding τ ι X.val hX x) =
        p (parentFace τ X hX) := by
  rw [label_parentPullback_crossing P τ ι d X hX]
  simp only [parentProfile, dite_eq_left hX]
  exact (Fin.cast_injective _).eq_iff

/-- Refinements of the old labels induce refinements of the full child
hierarchy, even though the parent map may identify different child classes. -/
theorem Labeling.Refines.parentPullback {P : Labeling V s a} {Q : Labeling V s b}
    (hQP : Q.Refines P) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (dP : Profile J s a) (dQ : Profile J s b) :
    (Q.parentPullback τ ι dQ).Refines (P.parentPullback τ ι dP) := by
  intro X x y hxy
  by_cases hX : Set.InjOn τ (↑X.val : Set J)
  · rw [label_parentPullback_crossing Q τ ι dQ X hX,
      label_parentPullback_crossing Q τ ι dQ X hX] at hxy
    rw [label_parentPullback_crossing P τ ι dP X hX,
      label_parentPullback_crossing P τ ι dP X hX]
    exact congrArg _ (hQP (parentFace τ X hX) (Fin.cast_injective _ hxy))
  · rw [label_parentPullback_collision P τ ι dP X hX,
      label_parentPullback_collision P τ ι dP X hX]

/-- Keeping every crossing label while replacing collision labels still
refines the entire actual pulled-back hierarchy, because its old collision
labels are constant. -/
theorem Labeling.refines_parentPullback_of_crossing_agreement
    (P : Labeling V s a) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (d : Profile J s a) (Q : Labeling W s a)
    (hkeep : ∀ X : ↥(completeFaces (I := J) s),
      Set.InjOn τ (↑X.val : Set J) → ∀ x,
        Q.label X x = (P.parentPullback τ ι d).label X x) :
    Q.Refines (P.parentPullback τ ι d) := by
  intro X x y hxy
  by_cases hX : Set.InjOn τ (↑X.val : Set J)
  · rw [← hkeep X hX x, ← hkeep X hX y]
    exact hxy
  · rw [label_parentPullback_collision P τ ι d X hX,
      label_parentPullback_collision P τ ι d X hX]

/-- Each selected old face inside a crossing image comes from a selected
child subface, with no global injectivity hypothesis on the parent map. -/
theorem exists_parentFace_eq (τ : J → I) (X : Finset J)
    (hX : Set.InjOn τ (↑X : Set J)) (Y : ↥(completeFaces (I := I) s))
    (hYX : Y.val ⊆ X.image τ) :
    ∃ (Z : ↥(completeFaces (I := J) s)) (hZX : Z.val ⊆ X),
      parentFace τ Z (hX.mono hZX) = Y := by
  let Z := preimageWithin τ X Y.val
  have hZX : Z ⊆ X := preimageWithin_subset τ X Y.val
  have himage : Z.image τ = Y.val := image_preimageWithin τ X hYX
  have hcard : Z.card = Y.val.card := by
    calc
      Z.card = (Z.image τ).card := (Finset.card_image_of_injOn (hX.mono hZX)).symm
      _ = Y.val.card := congrArg Finset.card himage
  have hZ : Z ∈ completeFaces (I := J) s := by
    apply (mem_completeFaces s Z).mpr
    rw [hcard]
    exact (mem_completeFaces s Y.val).mp Y.property
  exact ⟨⟨Z, hZ⟩, hZX, Subtype.ext himage⟩

variable [∀ i, Fintype (V i)] [∀ j, Fintype (W j)]

/-- On every crossing child face, the full actual coherent relation is
exactly the old relation tested on its embedded parent assignment. -/
theorem mem_relation_parentPullback_iff (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d : Profile J s a) (p : Profile I s a)
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) (x : LocalVertices W X) :
    x ∈ relation (P.parentPullback τ ι d) (parentProfile τ d p) X ↔
      parentEmbedding τ ι X hX x ∈ relation P p (X.image τ) := by
  rw [mem_relation, mem_relation]
  constructor
  · intro hx Y hYX
    obtain ⟨Z, hZX, rfl⟩ := exists_parentFace_eq τ X hX Y hYX
    have hz := (label_parentPullback_eq_parentProfile_iff P τ ι d p Z
      (hX.mono hZX) (restrict hZX x)).mp (hx Z hZX)
    rw [← restrict_parentEmbedding τ ι hZX hX x] at hz
    exact hz
  · intro hx Y hYX
    apply (label_parentPullback_eq_parentProfile_iff P τ ι d p Y
      (hX.mono hYX) (restrict hYX x)).mpr
    rw [← restrict_parentEmbedding τ ι hYX hX x]
    exact hx (parentFace τ Y (hX.mono hYX)) (Finset.image_subset_image hYX)

/-- Equality of the actual crossing relation with the old relation's preimage. -/
theorem relation_parentPullback (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d : Profile J s a) (p : Profile I s a)
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) :
    relation (P.parentPullback τ ι d) (parentProfile τ d p) X =
      Finset.univ.filter (fun x =>
        parentEmbedding τ ι X hX x ∈ relation P p (X.image τ)) := by
  ext x
  simp only [mem_relation_parentPullback_iff P τ ι d p X hX,
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- The actual image relation is the old relation inside the selected child box. -/
theorem image_relation_parentPullback (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d : Profile J s a) (p : Profile I s a)
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) :
    (relation (P.parentPullback τ ι d) (parentProfile τ d p) X).image
        (parentEmbedding τ ι X hX) =
      relation P p (X.image τ) ∩ parentBox τ ι X hX := by
  ext y
  simp only [Finset.mem_image, mem_relation_parentPullback_iff P τ ι d p X hX,
    Finset.mem_inter, mem_parentBox]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x, rfl⟩
  · rintro ⟨hy, x, rfl⟩
    exact ⟨x, hy, rfl⟩

/-- All actual proper-subface constraints also commute with the parent embedding. -/
theorem mem_lowerDomain_parentPullback_iff (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d : Profile J s a) (p : Profile I s a)
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) (x : LocalVertices W X) :
    x ∈ lowerDomain (relation (P.parentPullback τ ι d) (parentProfile τ d p)) X ↔
      parentEmbedding τ ι X hX x ∈ lowerDomain (relation P p) (X.image τ) := by
  rw [mem_lowerDomain_relation_iff, mem_lowerDomain_relation_iff]
  constructor
  · intro hx Y hYX hYcard
    obtain ⟨Z, hZX, rfl⟩ := exists_parentFace_eq τ X hX Y hYX
    have hZcard : Z.val.card < X.card := by
      simpa only [parentFace_val, Finset.card_image_of_injOn (hX.mono hZX),
        Finset.card_image_of_injOn hX] using hYcard
    have hz := (label_parentPullback_eq_parentProfile_iff P τ ι d p Z
      (hX.mono hZX) (restrict hZX x)).mp (hx Z hZX hZcard)
    rw [← restrict_parentEmbedding τ ι hZX hX x] at hz
    exact hz
  · intro hx Y hYX hYcard
    apply (label_parentPullback_eq_parentProfile_iff P τ ι d p Y
      (hX.mono hYX) (restrict hYX x)).mpr
    rw [← restrict_parentEmbedding τ ι hYX hX x]
    apply hx (parentFace τ Y (hX.mono hYX)) (Finset.image_subset_image hYX)
    simpa only [parentFace_val, Finset.card_image_of_injOn (hX.mono hYX),
      Finset.card_image_of_injOn hX] using hYcard

/-- The actual crossing lower boundary is the exact old-boundary preimage. -/
theorem lowerDomain_parentPullback (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d : Profile J s a) (p : Profile I s a)
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) :
    lowerDomain (relation (P.parentPullback τ ι d) (parentProfile τ d p)) X =
      Finset.univ.filter (fun x =>
        parentEmbedding τ ι X hX x ∈ lowerDomain (relation P p) (X.image τ)) := by
  ext x
  simp only [mem_lowerDomain_parentPullback_iff P τ ι d p X hX,
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- The embedded crossing boundary is precisely the old boundary in the actual child box. -/
theorem image_lowerDomain_parentPullback (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d : Profile J s a) (p : Profile I s a)
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) :
    (lowerDomain (relation (P.parentPullback τ ι d) (parentProfile τ d p)) X).image
        (parentEmbedding τ ι X hX) =
      lowerDomain (relation P p) (X.image τ) ∩ parentBox τ ι X hX := by
  ext y
  simp only [Finset.mem_image, mem_lowerDomain_parentPullback_iff P τ ι d p X hX,
    Finset.mem_inter, mem_parentBox]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x, rfl⟩
  · rintro ⟨hy, x, rfl⟩
    exact ⟨x, hy, rfl⟩

/-- Crossing boundary volume is measured in the actual parent box. -/
theorem card_lowerDomain_parentPullback (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d : Profile J s a) (p : Profile I s a)
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) :
    (lowerDomain (relation (P.parentPullback τ ι d) (parentProfile τ d p)) X).card =
      (lowerDomain (relation P p) (X.image τ) ∩ parentBox τ ι X hX).card := by
  rw [← image_lowerDomain_parentPullback P τ ι d p X hX,
    Finset.card_image_of_injective _ (parentEmbedding τ ι X hX).injective]

end SingletonTransfer.Regularity.ComplexPartition
