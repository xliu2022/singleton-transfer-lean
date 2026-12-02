module

public import SingletonTransfer.Regularity.HostSourceExtension

/-!
# The actual bounded lower-face labels as one whole-host source

The real labels of a raw triple face partition are included in one common
finite alphabet. An actual crossing lower-face reads exactly its original face
label. The source is defined on all unordered host vertex sets, using a
fixed default outside the original crossing lower-faces. No new label partition
or relower-face is supplied as an assumption.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open VertexRefinement

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] {V : I → Type v} {T r : ℕ}

/-- Include every actual old lower-face label in the common bounded alphabet. -/
def rawFaceColour (A : FacePartition (r + 2) I V) (hA : ∀ X, A.size X ≤ T)
    (e : Face (r + 1) I) (x : LocalVertices V e.val) : Fin T :=
  Fin.castLE (hA e) (A.label e x)

@[simp] theorem rawFaceColour_val (A : FacePartition (r + 2) I V)
    (hA : ∀ X, A.size X ≤ T) (e : Face (r + 1) I) (x : LocalVertices V e.val) :
    (A.rawFaceColour hA e x).val = (A.label e x).val := rfl

/-- Padding the alphabet loses no information about an actual face label. -/
theorem rawFaceColour_eq_iff (A : FacePartition (r + 2) I V)
    (hA : ∀ X, A.size X ≤ T) (e : Face (r + 1) I) (x y : LocalVertices V e.val) :
    A.rawFaceColour hA e x = A.rawFaceColour hA e y ↔ A.label e x = A.label e y := by
  constructor
  · intro h
    apply Fin.ext
    exact congrArg (fun z : Fin T => z.val) h
  · intro h
    exact congrArg (Fin.castLE (hA e)) h

variable [DecidableEq (Sigma V)]

/-- A total unordered-set source, with the actual old labels on crossing
lower-faces and a fixed default on all other sets. -/
def rawFaceHostSource (A : FacePartition (r + 2) I V) (hA : ∀ X, A.size X ≤ T)
    (hT : 0 < T) : Finset (Sigma V) → Fin T :=
  liftFaceSource (fun _ => (⟨0, hT⟩ : Fin T))
    (Function.Embedding.refl (Sigma V)) (A.rawFaceColour hA)

/-- The whole-host source reads exactly the original bounded lower-face label. -/
@[simp] theorem rawFaceHostSource_toEdge (A : FacePartition (r + 2) I V)
    (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    (e : Face (r + 1) I) (x : LocalVertices V e.val) :
    A.rawFaceHostSource hA hT (LocalVertices.toEdge x) = A.rawFaceColour hA e x := by
  have h := liftFaceSource_apply (fun _ => (⟨0, hT⟩ : Fin T))
    (Function.Embedding.refl (Sigma V)) (A.rawFaceColour hA) e x
  simpa only [rawFaceHostSource, Function.Embedding.coe_refl, Finset.image_id] using h

/-- Sets not represented by an original crossing lower-face have the fixed
default label. In particular this source does not encode a upper-source colour. -/
theorem rawFaceHostSource_eq_default (A : FacePartition (r + 2) I V)
    (hA : ∀ X, A.size X ≤ T) (hT : 0 < T) (E : Finset (Sigma V))
    (hE : ¬ ∃ (e : Face (r + 1) I) (x : LocalVertices V e.val), LocalVertices.toEdge x = E) :
    A.rawFaceHostSource hA hT E = ⟨0, hT⟩ := by
  apply liftFaceSource_eq_of_no_assignment
  rintro ⟨⟨e, x⟩, hx⟩
  apply hE
  refine ⟨e, x, ?_⟩
  simpa only [embeddedAssignmentEdge, Function.Embedding.coe_refl, Finset.image_id] using hx

/-- Parent-crossing child lower-faces read the actual old label on their parent
lower-face. Parent identities remain in the face geometry, not in the colour. -/
theorem rawFaceHostSource_parentEmbedding
    (A : FacePartition (r + 2) I V) (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    {J : Type w} {W : J → Type z} (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (e : Face (r + 1) J) (he : ParentCrossing τ e.val) (x : LocalVertices W e.val) :
    A.rawFaceHostSource hA hT
        ((LocalVertices.toEdge x).image (vertexMap τ ι)) =
      A.rawFaceColour hA (imageFace τ e he) (LocalVertices.parentEmbedding τ ι e.val he x) := by
  have h := (hostFaceSource_parentEmbedding (A.rawFaceHostSource hA hT) τ ι e he x).trans
    (rawFaceHostSource_toEdge A hA hT (imageFace τ e he)
      (LocalVertices.parentEmbedding τ ι e.val he x))
  simp only [hostFaceSource] at h
  convert h using 1
  apply congrArg (A.rawFaceHostSource hA hT)
  ext y
  simp only [Finset.mem_image]

end SingletonTransfer.Regularity.FacePartition
