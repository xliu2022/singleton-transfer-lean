module

public import SingletonTransfer.Regularity.VertexClassRestriction
public import SingletonTransfer.Regularity.ComplexRegularity

/-!
# Actual face tests on vertex subclasses

Coordinate injections preserve clique tests once their tested faces cover
every coordinate. In particular, a union of `q` codimension-one tests on a
face of rank at least two maps to a union of exactly `q` old face tests.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w

attribute [local instance] Classical.propDecidable

namespace LocalVertices

variable {I : Type u} {V : I → Type v} {W : I → Type w}
  [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] {r q : ℕ}

/-- Membership of a mapped assignment in the mapped lower-face system is exact. -/
theorem map_mem_cliqueDomain_image_iff (ι : ∀ i, W i ↪ V i)
    (S : ∀ Y : Face r I, Finset (LocalVertices W Y.val))
    (X : Finset I) (x : LocalVertices W X) :
    mapEmbedding ι X x ∈ cliqueDomain (fun Y => (S Y).image (mapEmbedding ι Y.val)) X ↔
      x ∈ cliqueDomain S X := by
  rw [mem_cliqueDomain, mem_cliqueDomain]
  constructor
  · intro h Y hYX
    have hy := h Y hYX
    change mapEmbedding ι Y.val (restrict hYX x) ∈ (S Y).image (mapEmbedding ι Y.val) at hy
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hy
    exact (mapEmbedding ι Y.val).injective heq ▸ hy
  · intro h Y hYX
    exact Finset.mem_image.mpr ⟨restrict hYX x, h Y hYX, rfl⟩

/-- Positive-rank lower faces covering each coordinate force every old
vertex to belong to its selected subclass. -/
theorem image_cliqueDomain_mapEmbedding (ι : ∀ i, W i ↪ V i)
    (S : ∀ Y : Face r I, Finset (LocalVertices W Y.val))
    (X : Finset I) (hr : 0 < r) (hrX : r ≤ X.card) :
    (cliqueDomain S X).image (mapEmbedding ι X) =
      cliqueDomain (fun Y => (S Y).image (mapEmbedding ι Y.val)) X := by
  ext a
  constructor
  · intro ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact (map_mem_cliqueDomain_image_iff ι S X x).mpr hx
  · intro ha
    have hrange (i : X) : ∃ x : W i.val, ι i.val x = a i := by
      obtain ⟨Y, hiY, hYX, hY⟩ := Finset.exists_subsuperset_card_eq
        (Finset.singleton_subset_iff.mpr i.property)
        (by simpa only [Finset.card_singleton] using Nat.succ_le_iff.mpr hr) hrX
      have hiy : i.val ∈ Y := hiY (Finset.mem_singleton_self i.val)
      have hy := (mem_cliqueDomain _ X a).mp ha (⟨Y, hY⟩ : Face r I) hYX
      obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hy
      exact ⟨y ⟨i.val, hiy⟩, congrFun heq ⟨i.val, hiy⟩⟩
    choose x hx using hrange
    have hmap : mapEmbedding ι X x = a := by
      funext i
      exact hx i
    refine Finset.mem_image.mpr ⟨x, ?_, hmap⟩
    exact (map_mem_cliqueDomain_image_iff ι S X x).mp (hmap.symm ▸ ha)

/-- Taking the image of a union retains the same number of clique tests. -/
theorem image_cliqueUnion_mapEmbedding (ι : ∀ i, W i ↪ V i)
    (S : Fin q → ∀ Y : Face r I, Finset (LocalVertices W Y.val))
    (X : Finset I) (hr : 0 < r) (hrX : r ≤ X.card) :
    (cliqueUnion S X).image (mapEmbedding ι X) =
      cliqueUnion (fun j Y => (S j Y).image (mapEmbedding ι Y.val)) X := by
  ext a
  simp only [Finset.mem_image, mem_cliqueUnion]
  constructor
  · rintro ⟨x, ⟨j, hx⟩, rfl⟩
    exact ⟨j, (map_mem_cliqueDomain_image_iff ι (S j) X x).mpr hx⟩
  · rintro ⟨j, ha⟩
    rw [← image_cliqueDomain_mapEmbedding ι (S j) X hr hrX] at ha
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp ha
    exact ⟨x, ⟨j, hx⟩, heq⟩

end LocalVertices

namespace FacePartition

open LocalVertices

variable {I : Type u} [LinearOrder I]
  {V : I → Type v} {W : I → Type w}
  [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] {k q : ℕ}

/-- Every actual subclass test is an old face test with the identical `q`.
Rank at least two ensures that the codimension-one faces see every vertex. -/
theorem FaceTest.image_mapEmbedding (ι : ∀ i, W i ↪ V i) (hk : 2 ≤ k)
    (e : Face k I) {B : Finset (LocalVertices W e.val)} (hB : FaceTest q e B) :
    FaceTest q e (B.image (mapEmbedding ι e.val)) := by
  obtain ⟨S, rfl⟩ := hB
  refine ⟨fun Y j => (S Y j).image (mapEmbedding ι Y.val), ?_⟩
  rw [witnessUnion_eq_cliqueUnion (by omega),
    witnessUnion_eq_cliqueUnion (by omega),
    image_cliqueUnion_mapEmbedding ι _ e.val (by omega) (by rw [e.property]; omega)]

end FacePartition
end SingletonTransfer.Regularity
