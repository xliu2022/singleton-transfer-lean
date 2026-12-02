module

public import SingletonTransfer.Regularity.ParentHierarchyPullback

/-!
# Arbitrary child profiles on a crossing local face

A child profile need not be the global lift of one old profile: disjoint
child faces can use the same parent face with different labels. On each
single crossing face, however, all selected subfaces have unique parent
images. The explicit local parent profile below records those labels and
uses an old default profile only away from that face. Thus the crossing
relation and boundary identities apply to every child profile.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]
  {V : I → Type w} {W : J → Type z} {s : ℕ} {a : ℕ → ℕ}

/-- The unique selected child subface over an old face inside a crossing image. -/
def childFace (τ : J → I) (X : Finset J) (hX : Set.InjOn τ (↑X : Set J))
    (Y : ↥(completeFaces (I := I) s)) (hYX : Y.val ⊆ X.image τ) :
    ↥(completeFaces (I := J) s) :=
  ⟨preimageWithin τ X Y.val, by
    apply (mem_completeFaces s _).mpr
    have hZ := preimageWithin_subset τ X Y.val
    have hcard : (preimageWithin τ X Y.val).card = Y.val.card := by
      rw [← Finset.card_image_of_injOn (hX.mono hZ), image_preimageWithin τ X hYX]
    rw [hcard]
    exact (mem_completeFaces s Y.val).mp Y.property⟩

@[simp] theorem childFace_val (τ : J → I) (X : Finset J)
    (hX : Set.InjOn τ (↑X : Set J))
    (Y : ↥(completeFaces (I := I) s)) (hYX : Y.val ⊆ X.image τ) :
    (childFace τ X hX Y hYX).val = preimageWithin τ X Y.val := rfl

theorem childFace_subset (τ : J → I) (X : Finset J)
    (hX : Set.InjOn τ (↑X : Set J))
    (Y : ↥(completeFaces (I := I) s)) (hYX : Y.val ⊆ X.image τ) :
    (childFace τ X hX Y hYX).val ⊆ X := preimageWithin_subset τ X Y.val

/-- The selected child face and its old image have the same rank. -/
theorem card_childFace (τ : J → I) (X : Finset J)
    (hX : Set.InjOn τ (↑X : Set J))
    (Y : ↥(completeFaces (I := I) s)) (hYX : Y.val ⊆ X.image τ) :
    (childFace τ X hX Y hYX).val.card = Y.val.card := by
  rw [childFace_val, ← Finset.card_image_of_injOn
    (hX.mono (preimageWithin_subset τ X Y.val)), image_preimageWithin τ X hYX]

/-- Returning from a crossing child face through its parent image recovers that face. -/
theorem childFace_parentFace (τ : J → I) (X : Finset J)
    (hX : Set.InjOn τ (↑X : Set J)) (Y : ↥(completeFaces (I := J) s))
    (hYX : Y.val ⊆ X) :
    childFace τ X hX (parentFace τ Y (hX.mono hYX))
      (Finset.image_subset_image hYX) = Y := by
  apply Subtype.ext
  exact preimageWithin_image τ X hX hYX

/-- Read a child profile on one crossing face into an old complete profile;
labels outside its parent image are supplied by an explicit old default. -/
def profileOnParent (τ : J → I) (X : Finset J) (hX : Set.InjOn τ (↑X : Set J))
    (q : Profile J s a) (p₀ : Profile I s a) : Profile I s a :=
  fun Y => if hYX : Y.val ⊆ X.image τ then
    Fin.cast (congrArg a (card_childFace τ X hX Y hYX)) (q (childFace τ X hX Y hYX))
  else p₀ Y

/-- The local parent profile lifts back to every prescribed selected child subface. -/
theorem parentProfile_profileOnParent (τ : J → I) (X : Finset J)
    (hX : Set.InjOn τ (↑X : Set J)) (q d : Profile J s a) (p₀ : Profile I s a)
    (Y : ↥(completeFaces (I := J) s)) (hYX : Y.val ⊆ X) :
    parentProfile τ d (profileOnParent τ X hX q p₀) Y = q Y := by
  have hs : (parentFace τ Y (hX.mono hYX)).val ⊆ X.image τ :=
    Finset.image_subset_image hYX
  simp only [parentProfile, dite_eq_left (hX.mono hYX), profileOnParent, dite_eq_left hs]
  apply Fin.ext
  change (q (childFace τ X hX (parentFace τ Y (hX.mono hYX))
    (Finset.image_subset_image hYX))).val = (q Y).val
  rw [childFace_parentFace τ X hX Y hYX]

/-- The full restricted profiles agree, not only their top label. -/
theorem restrictProfile_parentProfile_profileOnParent (τ : J → I) (X : Finset J)
    (hX : Set.InjOn τ (↑X : Set J)) (q d : Profile J s a) (p₀ : Profile I s a) :
    restrictProfile (parentProfile τ d (profileOnParent τ X hX q p₀)) X =
      restrictProfile q X := by
  funext Y
  simp only [restrictProfile_apply,
    parentProfile_profileOnParent τ X hX q d p₀ (liftFace X Y) (liftFace_subset X Y)]

variable [∀ i, Fintype (V i)] [∀ j, Fintype (W j)]

omit [∀ i, Fintype (V i)] in
/-- Every child profile has the same local relation as its explicit old-profile lift. -/
theorem relation_profileOnParent (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d q : Profile J s a) (p₀ : Profile I s a)
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) :
    relation (P.parentPullback τ ι d) q X =
      relation (P.parentPullback τ ι d)
        (parentProfile τ d (profileOnParent τ X hX q p₀)) X := by
  rw [← fiber_restrict_eq_relation, ← fiber_restrict_eq_relation,
    restrictProfile_parentProfile_profileOnParent]

/-- Arbitrary child-profile relations are exact old-relation preimages on crossing faces. -/
theorem relation_parentPullback_arbitrary_profile (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d q : Profile J s a) (p₀ : Profile I s a)
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) :
    relation (P.parentPullback τ ι d) q X =
      Finset.univ.filter (fun x => parentEmbedding τ ι X hX x ∈
        relation P (profileOnParent τ X hX q p₀) (X.image τ)) := by
  rw [relation_profileOnParent P τ ι d q p₀ X hX, relation_parentPullback]

omit [∀ i, Fintype (V i)] in
/-- Every proper-subface label of an arbitrary child profile has that same old interpretation. -/
theorem lowerDomain_profileOnParent (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d q : Profile J s a) (p₀ : Profile I s a)
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) :
    lowerDomain (relation (P.parentPullback τ ι d) q) X =
      lowerDomain (relation (P.parentPullback τ ι d)
        (parentProfile τ d (profileOnParent τ X hX q p₀))) X := by
  ext x
  rw [mem_lowerDomain_relation_iff, mem_lowerDomain_relation_iff]
  apply forall_congr'
  intro Y
  apply forall_congr'
  intro hYX
  rw [parentProfile_profileOnParent τ X hX q d p₀ Y hYX]

/-- Actual lower boundaries of arbitrary child profiles are exact old-boundary preimages. -/
theorem lowerDomain_parentPullback_arbitrary_profile (P : Labeling V s a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (d q : Profile J s a) (p₀ : Profile I s a)
    (X : Finset J) (hX : Set.InjOn τ (↑X : Set J)) :
    lowerDomain (relation (P.parentPullback τ ι d) q) X =
      Finset.univ.filter (fun x => parentEmbedding τ ι X hX x ∈
        lowerDomain (relation P (profileOnParent τ X hX q p₀)) (X.image τ)) := by
  rw [lowerDomain_profileOnParent P τ ι d q p₀ X hX, lowerDomain_parentPullback]

end SingletonTransfer.Regularity.ComplexPartition
