module

public import SingletonTransfer.Regularity.LocalSubprofileRead
public import SingletonTransfer.Regularity.ParentPairSubfaces

/-!
# Decoding an old raw upper-face profile from an actual child lower-face hierarchy

The parent identity of each lower-face is determined by the child face and its
parent map. Reading all genuine lower-face labels from the new local
profile, applying the actual lower-face decoders, and returning to each old
lower-face alphabet gives one old upper-face profile. On a parent-crossing upper-face
it agrees exactly whenever its all decoded lower-face values agree.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open ComplexPartition LocalVertices

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] {V : I → Type w}
  {J : Type v} [Fintype J] {W : J → Type z} {b : ℕ → ℕ} {T r : ℕ}

/-- Return a bounded source value to the actual old lower-face alphabet. Values
outside that alphabet have the explicit valid fallback label zero. -/
def recoverFaceLabel (A : FacePartition (r + 2) I V) (D : Face (r + 1) I) (j : Fin T) :
    Fin (A.size D) :=
  if h : j.val < A.size D then ⟨j.val, h⟩ else ⟨0, A.size_pos D⟩

/-- A correctly decoded old value never uses the fallback. -/
theorem recoverFaceLabel_eq_of_val (A : FacePartition (r + 2) I V) (D : Face (r + 1) I)
    (j : Fin T) (l : Fin (A.size D)) (h : j.val = l.val) :
    A.recoverFaceLabel D j = l := by
  have hj : j.val < A.size D := h ▸ l.isLt
  simp only [recoverFaceLabel, dite_eq_left hj]
  exact Fin.ext h

/-- Decode all parent codimension-one face labels from the same local
lower-rank profile. Parent types may repeat outside this selected face. -/
def decodeParentFaceProfile (A : FacePartition (r + 2) I V) (τ : J → I)
    (decodeTop : ∀ D : Face (r + 1) J, ComplexPartition.Profile D.val (r + 1) b → Fin T)
    (e : Face (r + 2) J) (he : Set.InjOn τ (↑e.val : Set J))
    (p : ComplexPartition.Profile e.val (r + 1) b) : A.Profile (imageFace τ e he) :=
  fun i =>
    let D := KGraph.faceTuple (imageFace τ e he).val (imageFace τ e he).property i
    let hD := KGraph.faceTuple_subset (imageFace τ e he).val (imageFace τ e he).property i
    let Y := parentSubface τ e.val he D hD
    A.recoverFaceLabel D (decodeTop Y (readLocalProfile e.val p Y.val
      (parentSubface_subset τ e.val he D hD)))

/-- Correct actual lower-face values recover exactly the old raw profile
of the same embedded assignment, with the parent's coordinate order. -/
theorem decodeParentFaceProfile_of_face_values
    (A : FacePartition (r + 2) I V) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (Q : Labeling W (r + 1) b) (decodeTop : ∀ D : Face (r + 1) J, ComplexPartition.Profile D.val (r + 1) b → Fin T)
    (e : Face (r + 2) J) (he : Set.InjOn τ (↑e.val : Set J)) (x : LocalVertices W e.val)
    (hvalues : ∀ (D : Face (r + 1) I) (hD : D.val ⊆ e.val.image τ),
      (decodeTop (parentSubface τ e.val he D hD)
        (ofAssignment (Q.restrict (parentSubface τ e.val he D hD).val)
          (restrict (parentSubface_subset τ e.val he D hD) x))).val =
        (A.label D (restrict hD (parentEmbedding τ ι e.val he x))).val) :
    A.decodeParentFaceProfile τ decodeTop e he (ofAssignment (Q.restrict e.val) x) =
      A.profile (imageFace τ e he) (parentEmbedding τ ι e.val he x) := by
  funext i
  apply recoverFaceLabel_eq_of_val
  simpa only [readLocalProfile_ofAssignment, FacePartition.profile] using hvalues
    (KGraph.faceTuple (imageFace τ e he).val (imageFace τ e he).property i)
    (KGraph.faceTuple_subset (imageFace τ e he).val (imageFace τ e he).property i)

/-- A total decoder retains the genuine parent face identity. Colliding
parent faces receive an explicit raw-label default. -/
def parentRawFaceProfileDecoder (A : FacePartition (r + 2) I V) (τ : J → I)
    (decodeTop : ∀ D : Face (r + 1) J, ComplexPartition.Profile D.val (r + 1) b → Fin T) {Outside : Type t}
    (fallback : Outside ⊕ (Σ E : Face (r + 2) I, A.Profile E))
    (e : Face (r + 2) J) (p : ComplexPartition.Profile e.val (r + 1) b) :
    Outside ⊕ (Σ E : Face (r + 2) I, A.Profile E) :=
  if he : Set.InjOn τ (↑e.val : Set J) then
    Sum.inr ⟨imageFace τ e he, A.decodeParentFaceProfile τ decodeTop e he p⟩
  else fallback

/-- On a crossing face the total decoder uses precisely the computed
parent upper-face and its actual decoded old lower-face labels. -/
theorem parentRawFaceProfileDecoder_crossing (A : FacePartition (r + 2) I V) (τ : J → I)
    (decodeTop : ∀ D : Face (r + 1) J, ComplexPartition.Profile D.val (r + 1) b → Fin T) {Outside : Type t}
    (fallback : Outside ⊕ (Σ E : Face (r + 2) I, A.Profile E))
    (e : Face (r + 2) J) (he : Set.InjOn τ (↑e.val : Set J))
    (p : ComplexPartition.Profile e.val (r + 1) b) :
    A.parentRawFaceProfileDecoder τ decodeTop fallback e p =
      Sum.inr ⟨imageFace τ e he, A.decodeParentFaceProfile τ decodeTop e he p⟩ := by
  simp only [parentRawFaceProfileDecoder, dite_eq_left he]

end SingletonTransfer.Regularity.FacePartition
