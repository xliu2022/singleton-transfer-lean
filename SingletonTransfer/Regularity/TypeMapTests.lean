module

public import SingletonTransfer.Regularity.TypeMapPullback
public import SingletonTransfer.Regularity.ComplexRegularity

/-!
# Face tests under locally injective type maps

Relabelling a face by its distinct types transports every union of face
tests, with exactly the original number of tests. The construction is local
to the selected face and does not require global injectivity of the type map.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w

attribute [local instance] Classical.propDecidable

namespace LocalVertices

variable {I : Type u} {J : Type w} [DecidableEq I] [DecidableEq J]
  {V : I → Type v} [∀ i, Fintype (V i)]

/-- Pull an assignment to just the indices of a fixed face lying over it. -/
def pullWithin (f : J → I) (X : Finset J) (Y : Finset I)
    (a : LocalVertices V Y) :
    LocalVertices (fun j => V (f j)) (preimageWithin f X Y) :=
  fun j => a ⟨f j.val, ((mem_preimageWithin f X Y j.val).mp j.property).2⟩

omit [DecidableEq J] [∀ i, Fintype (V i)] in
theorem pullWithin_restrict (f : J → I) (X : Finset J) {Y : Finset I}
    (hY : Y ⊆ X.image f) (a : LocalVertices V (X.image f)) :
    pullWithin f X Y (restrict hY a) =
      restrict (preimageWithin_subset f X Y) (pull f X a) := rfl

/-- View actual source relations as relations on the corresponding types,
using only the selected source face. -/
def pushRelationsWithin (f : J → I) (X : Finset J)
    (R : ∀ Z : Finset J, Finset (LocalVertices (fun j => V (f j)) Z))
    (Y : Finset I) : Finset (LocalVertices V Y) :=
  Finset.univ.filter fun a => pullWithin f X Y a ∈ R (preimageWithin f X Y)

omit [DecidableEq J] in
@[simp] theorem mem_pushRelationsWithin (f : J → I) (X : Finset J)
    (R : ∀ Z : Finset J, Finset (LocalVertices (fun j => V (f j)) Z))
    (Y : Finset I) (a : LocalVertices V Y) :
    a ∈ pushRelationsWithin f X R Y ↔
      pullWithin f X Y a ∈ R (preimageWithin f X Y) := by
  simp only [pushRelationsWithin, Finset.mem_filter, Finset.mem_univ, true_and]

omit [DecidableEq J] in
/-- Clique tests of any fixed rank are unchanged by an injective local
type assignment. -/
theorem pull_mem_cliqueDomain_iff (f : J → I) (X : Finset J)
    (hf : Set.InjOn f (↑X : Set J))
    (R : ∀ Z : Finset J, Finset (LocalVertices (fun j => V (f j)) Z))
    (r : ℕ) (a : LocalVertices V (X.image f)) :
    pull f X a ∈ cliqueDomain (fun Z : Face r J => R Z.val) X ↔
      a ∈ cliqueDomain (fun Y : Face r I => pushRelationsWithin f X R Y.val)
        (X.image f) := by
  constructor
  · intro ha
    rw [mem_cliqueDomain] at ha ⊢
    intro Y hYX
    rw [mem_pushRelationsWithin, pullWithin_restrict]
    let Z := preimageWithin f X Y.val
    have hZX : Z ⊆ X := preimageWithin_subset f X Y.val
    have himg : Z.image f = Y.val := image_preimageWithin f X hYX
    have hc : Z.card = r := by
      rw [← Finset.card_image_of_injOn (hf.mono hZX), himg, Y.property]
    exact ha ⟨Z, hc⟩ hZX
  · intro ha
    rw [mem_cliqueDomain] at ha ⊢
    intro Z hZX
    have hc : (Z.val.image f).card = r :=
      (Finset.card_image_of_injOn (hf.mono hZX)).trans Z.property
    have hz := ha ⟨Z.val.image f, hc⟩ (Finset.image_subset_image hZX)
    rw [mem_pushRelationsWithin, pullWithin_restrict] at hz
    have he : preimageWithin f X (Z.val.image f) = Z.val :=
      preimageWithin_image f X hf hZX
    have hcongr : ∀ (W : Finset J) (hW : W ⊆ X), W = Z.val →
        (restrict hW (pull f X a) ∈ R W ↔ restrict hZX (pull f X a) ∈ R Z.val) := by
      intro W hW heq
      subst W
      rfl
    exact (hcongr _ _ he).mp hz

end LocalVertices

namespace FacePartition

open LocalVertices

variable {I : Type u} {J : Type w} [LinearOrder I] [LinearOrder J]
  [DecidableEq I] [DecidableEq J]
  {V : I → Type v} [∀ i, Fintype (V i)] {k q : ℕ}

/-- The image face has the same rank under a locally injective type map. -/
abbrev imageFace (f : J → I) (e : Face k J) (hf : Set.InjOn f (↑e.val : Set J)) :
    Face k I :=
  ⟨e.val.image f, (Finset.card_image_of_injOn hf).trans e.property⟩

/-- Every face-union test is carried back to the image types, preserving
its exact number of constituent tests. -/
theorem FaceTest.image_pullEquiv_symm (hk : 0 < k) (f : J → I) (e : Face k J)
    (hf : Set.InjOn f (↑e.val : Set J))
    {B : Finset (LocalVertices (fun j => V (f j)) e.val)}
    (hB : FaceTest q e B) :
    FaceTest q (imageFace f e hf) (B.image (pullEquiv f e.val hf).symm) := by
  obtain ⟨S, rfl⟩ := hB
  let R (j : Fin q) (Z : Finset J) : Finset (LocalVertices (fun z => V (f z)) Z) :=
    if hZ : Z.card = k - 1 then S ⟨Z, hZ⟩ j else Finset.univ
  let T (Y : Face (k - 1) I) (j : Fin q) := pushRelationsWithin f e.val (R j) Y.val
  refine ⟨T, ?_⟩
  ext a
  rw [witnessUnion_eq_cliqueUnion hk, mem_cliqueUnion]
  have hmem : a ∈ (witnessUnion S e).image (pullEquiv f e.val hf).symm ↔
      pull f e.val a ∈ witnessUnion S e := by
    constructor
    · rintro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      have he : pull f e.val ((pullEquiv f e.val hf).symm b) = b :=
        (pullEquiv f e.val hf).apply_symm_apply b
      rwa [he]
    · intro ha
      refine Finset.mem_image.mpr ⟨pull f e.val a, ha, ?_⟩
      exact (pullEquiv f e.val hf).symm_apply_apply a
  rw [hmem, witnessUnion_eq_cliqueUnion hk, mem_cliqueUnion]
  apply exists_congr
  intro j
  have heq : (fun Z : Face (k - 1) J => R j Z.val) = (fun Z => S Z j) := by
    funext Z
    simp only [R, Z.property, ↓reduceDIte]
  rw [← heq]
  exact (pull_mem_cliqueDomain_iff f e.val hf (R j) (k - 1) a).symm

end FacePartition
end SingletonTransfer.Regularity
