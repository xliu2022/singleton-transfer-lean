module

public import SingletonTransfer.Regularity.HostSourceExtension

/-!
# The actual bounded pair labels as one whole-host source

The real labels of a raw triple face partition are included in one common
finite alphabet. An actual crossing pair reads exactly its original face
label. The source is defined on all unordered host vertex sets, using a
fixed default outside the original crossing pairs. No new label partition
or repair is supplied as an assumption.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open VertexRefinement

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] {V : I → Type v} {T : ℕ}

/-- Include every actual old pair label in the common bounded alphabet. -/
def rawPairColour (A : FacePartition 3 I V) (hA : ∀ X, A.size X ≤ T)
    (e : Face 2 I) (x : LocalVertices V e.val) : Fin T :=
  Fin.castLE (hA e) (A.label e x)

@[simp] theorem rawPairColour_val (A : FacePartition 3 I V)
    (hA : ∀ X, A.size X ≤ T) (e : Face 2 I) (x : LocalVertices V e.val) :
    (A.rawPairColour hA e x).val = (A.label e x).val := rfl

/-- Padding the alphabet loses no information about an actual face label. -/
theorem rawPairColour_eq_iff (A : FacePartition 3 I V)
    (hA : ∀ X, A.size X ≤ T) (e : Face 2 I) (x y : LocalVertices V e.val) :
    A.rawPairColour hA e x = A.rawPairColour hA e y ↔ A.label e x = A.label e y := by
  constructor
  · intro h
    apply Fin.ext
    exact congrArg (fun z : Fin T => z.val) h
  · intro h
    exact congrArg (Fin.castLE (hA e)) h

variable [DecidableEq (Sigma V)]

/-- A total unordered-set source, with the actual old labels on crossing
pairs and a fixed default on all other sets. -/
def rawPairHostSource (A : FacePartition 3 I V) (hA : ∀ X, A.size X ≤ T)
    (hT : 0 < T) : Finset (Sigma V) → Fin T :=
  liftFaceSource (fun _ => (⟨0, hT⟩ : Fin T))
    (Function.Embedding.refl (Sigma V)) (A.rawPairColour hA)

/-- The whole-host source reads exactly the original bounded pair label. -/
@[simp] theorem rawPairHostSource_toEdge (A : FacePartition 3 I V)
    (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    (e : Face 2 I) (x : LocalVertices V e.val) :
    A.rawPairHostSource hA hT (LocalVertices.toEdge x) = A.rawPairColour hA e x := by
  have h := liftFaceSource_apply (fun _ => (⟨0, hT⟩ : Fin T))
    (Function.Embedding.refl (Sigma V)) (A.rawPairColour hA) e x
  simpa only [rawPairHostSource, Function.Embedding.coe_refl, Finset.image_id] using h

/-- Sets not represented by an original crossing pair have the fixed
default label. In particular this source does not encode a triple colour. -/
theorem rawPairHostSource_eq_default (A : FacePartition 3 I V)
    (hA : ∀ X, A.size X ≤ T) (hT : 0 < T) (E : Finset (Sigma V))
    (hE : ¬ ∃ (e : Face 2 I) (x : LocalVertices V e.val), LocalVertices.toEdge x = E) :
    A.rawPairHostSource hA hT E = ⟨0, hT⟩ := by
  apply liftFaceSource_eq_of_no_assignment
  rintro ⟨⟨e, x⟩, hx⟩
  apply hE
  refine ⟨e, x, ?_⟩
  simpa only [embeddedAssignmentEdge, Function.Embedding.coe_refl, Finset.image_id] using hx

/-- Parent-crossing child pairs read the actual old label on their parent
pair. Parent identities remain in the face geometry, not in the colour. -/
theorem rawPairHostSource_parentEmbedding
    (A : FacePartition 3 I V) (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    {J : Type w} {W : J → Type z} (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (e : Face 2 J) (he : ParentCrossing τ e.val) (x : LocalVertices W e.val) :
    A.rawPairHostSource hA hT
        ((LocalVertices.toEdge x).image (vertexMap τ ι)) =
      A.rawPairColour hA (imageFace τ e he) (LocalVertices.parentEmbedding τ ι e.val he x) := by
  have h := (hostFaceSource_parentEmbedding (A.rawPairHostSource hA hT) τ ι e he x).trans
    (rawPairHostSource_toEdge A hA hT (imageFace τ e he)
      (LocalVertices.parentEmbedding τ ι e.val he x))
  simp only [hostFaceSource] at h
  convert h using 1
  apply congrArg (A.rawPairHostSource hA hT)
  ext y
  simp only [Finset.mem_image]

end SingletonTransfer.Regularity.FacePartition
