module

public import SingletonTransfer.Reduced.Basic

/-!
# Reconstructing a constituent from a face and an extension

A face together with one new index determines its constituent and the
coordinate belonging to the original face. These identities let simultaneous
sampling constraints be stated on face/extension pairs and then used on every
coordinate of every constituent.
-/

@[expose] public section

namespace SingletonTransfer.ReducedGraph

universe u

variable {k : ℕ} {I : Type u} [LinearOrder I]

/-- Adjoin a new index to a face of size `k-1`. -/
def extensionFace (hk : 0 < k) (X : Face (k - 1) I) (z : I) (hz : z ∉ X.val) :
    Face k I :=
  ⟨insert z X.val, by rw [Finset.card_insert_of_notMem hz, X.property]; omega⟩

/-- The coordinate of the constituent whose class is the original face. -/
noncomputable def extensionPosition (hk : 0 < k)
    (X : Face (k - 1) I) (z : I) (hz : z ∉ X.val) : Fin k :=
  (KGraph.faceTuple_surjective (extensionFace hk X z hz).val
    (extensionFace hk X z hz).property hk X (Finset.subset_insert _ _)).choose

@[simp] theorem faceTuple_extensionPosition (hk : 0 < k)
    (X : Face (k - 1) I) (z : I) (hz : z ∉ X.val) :
    KGraph.faceTuple (extensionFace hk X z hz).val
      (extensionFace hk X z hz).property (extensionPosition hk X z hz) = X :=
  (KGraph.faceTuple_surjective (extensionFace hk X z hz).val
    (extensionFace hk X z hz).property hk X (Finset.subset_insert _ _)).choose_spec

theorem deletedVertex_not_mem_face (e : Face k I) (i : Fin k) :
    e.val.orderEmbOfFin e.property i ∉ (KGraph.faceTuple e.val e.property i).val :=
  Finset.notMem_erase _ _

@[simp] theorem extensionFace_faceTuple (hk : 0 < k) (e : Face k I) (i : Fin k) :
    extensionFace hk (KGraph.faceTuple e.val e.property i)
      (e.val.orderEmbOfFin e.property i) (deletedVertex_not_mem_face e i) = e := by
  apply Subtype.ext
  exact Finset.insert_erase (e.val.orderEmbOfFin_mem e.property i)

@[simp] theorem extensionPosition_faceTuple (hk : 0 < k) (e : Face k I) (i : Fin k) :
    extensionPosition hk (KGraph.faceTuple e.val e.property i)
      (e.val.orderEmbOfFin e.property i) (deletedVertex_not_mem_face e i) = i := by
  apply KGraph.faceTuple_injective e.val e.property
  have h := faceTuple_extensionPosition hk (KGraph.faceTuple e.val e.property i)
    (e.val.orderEmbOfFin e.property i) (deletedVertex_not_mem_face e i)
  simpa only [extensionFace_faceTuple] using h

/-- Inserting an extension stays in a specified surviving index set. -/
theorem extensionFace_subset (hk : 0 < k)
    (X : Face (k - 1) I) (z : I) (hz : z ∉ X.val)
    {M : Finset I} (hX : X.val ⊆ M) (hzM : z ∈ M) :
    (extensionFace hk X z hz).val ⊆ M :=
  Finset.insert_subset hzM hX

end SingletonTransfer.ReducedGraph
