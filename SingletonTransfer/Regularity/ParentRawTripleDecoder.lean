module

public import SingletonTransfer.Regularity.LocalPairProfileRead
public import SingletonTransfer.Regularity.ParentPairSubfaces

/-!
# Decoding an old raw triple profile from an actual child pair hierarchy

The parent identity of each pair is determined by the child face and its
parent map. Reading the three genuine pair labels from the new local
profile, applying the actual pair decoders, and returning to each old
pair alphabet gives one old triple profile. On a parent-crossing triple
it agrees exactly whenever its three decoded pair values agree.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open ComplexPartition LocalVertices

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] {V : I → Type w}
  {J : Type v} [Fintype J] {W : J → Type z} {b : ℕ → ℕ} {T : ℕ}

/-- Return a bounded source value to the actual old pair alphabet. Values
outside that alphabet have the explicit valid fallback label zero. -/
def recoverPairLabel (A : FacePartition 3 I V) (D : Face 2 I) (j : Fin T) :
    Fin (A.size D) :=
  if h : j.val < A.size D then ⟨j.val, h⟩ else ⟨0, A.size_pos D⟩

/-- A correctly decoded old value never uses the fallback. -/
theorem recoverPairLabel_eq_of_val (A : FacePartition 3 I V) (D : Face 2 I)
    (j : Fin T) (l : Fin (A.size D)) (h : j.val = l.val) :
    A.recoverPairLabel D j = l := by
  have hj : j.val < A.size D := h ▸ l.isLt
  simp only [recoverPairLabel, dite_eq_left hj]
  exact Fin.ext h

/-- Decode all three parent deletion-pair labels from the same local
rank-two profile. Parent types may repeat outside this selected face. -/
def decodeParentTripleProfile (A : FacePartition 3 I V) (τ : J → I)
    (decode₂ : ∀ _D : Face 2 J, Fin (b 2) → Fin T)
    (e : Face 3 J) (he : Set.InjOn τ (↑e.val : Set J))
    (p : ComplexPartition.Profile e.val 2 b) : A.Profile (imageFace τ e he) :=
  fun i =>
    let D := KGraph.faceTuple (imageFace τ e he).val (imageFace τ e he).property i
    let hD := KGraph.faceTuple_subset (imageFace τ e he).val (imageFace τ e he).property i
    let Y := parentSubface τ e.val he D hD
    A.recoverPairLabel D (decode₂ Y (readLocalPair e.val p Y
      (parentSubface_subset τ e.val he D hD)))

/-- Three correct actual pair values recover exactly the old raw profile
of the same embedded assignment, with the parent's coordinate order. -/
theorem decodeParentTripleProfile_of_pair_values
    (A : FacePartition 3 I V) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (Q : Labeling W 2 b) (decode₂ : ∀ _D : Face 2 J, Fin (b 2) → Fin T)
    (e : Face 3 J) (he : Set.InjOn τ (↑e.val : Set J)) (x : LocalVertices W e.val)
    (hvalues : ∀ (D : Face 2 I) (hD : D.val ⊆ e.val.image τ),
      (decode₂ (parentSubface τ e.val he D hD)
        (Q.topLabel (parentSubface τ e.val he D hD)
          (restrict (parentSubface_subset τ e.val he D hD) x))).val =
        (A.label D (restrict hD (parentEmbedding τ ι e.val he x))).val) :
    A.decodeParentTripleProfile τ decode₂ e he (ofAssignment (Q.restrict e.val) x) =
      A.profile (imageFace τ e he) (parentEmbedding τ ι e.val he x) := by
  funext i
  apply recoverPairLabel_eq_of_val
  simpa only [readLocalPair_ofAssignment, FacePartition.profile] using hvalues
    (KGraph.faceTuple (imageFace τ e he).val (imageFace τ e he).property i)
    (KGraph.faceTuple_subset (imageFace τ e he).val (imageFace τ e he).property i)

/-- A total decoder retains the genuine parent face identity. Colliding
parent faces receive an explicit raw-label default. -/
def parentRawProfileDecoder (A : FacePartition 3 I V) (τ : J → I)
    (decode₂ : ∀ _D : Face 2 J, Fin (b 2) → Fin T) {Outside : Type t}
    (fallback : Outside ⊕ (Σ E : Face 3 I, A.Profile E))
    (e : Face 3 J) (p : ComplexPartition.Profile e.val 2 b) :
    Outside ⊕ (Σ E : Face 3 I, A.Profile E) :=
  if he : Set.InjOn τ (↑e.val : Set J) then
    Sum.inr ⟨imageFace τ e he, A.decodeParentTripleProfile τ decode₂ e he p⟩
  else fallback

omit [Fintype J] in
/-- On a crossing face the total decoder uses precisely the computed
parent triple and its actual three decoded old pair labels. -/
theorem parentRawProfileDecoder_crossing (A : FacePartition 3 I V) (τ : J → I)
    (decode₂ : ∀ _D : Face 2 J, Fin (b 2) → Fin T) {Outside : Type t}
    (fallback : Outside ⊕ (Σ E : Face 3 I, A.Profile E))
    (e : Face 3 J) (he : Set.InjOn τ (↑e.val : Set J))
    (p : ComplexPartition.Profile e.val 2 b) :
    A.parentRawProfileDecoder τ decode₂ fallback e p =
      Sum.inr ⟨imageFace τ e he, A.decodeParentTripleProfile τ decode₂ e he p⟩ := by
  simp only [parentRawProfileDecoder, dite_eq_left he]

end SingletonTransfer.Regularity.FacePartition
