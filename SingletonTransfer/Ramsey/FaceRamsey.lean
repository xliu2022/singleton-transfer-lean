module

public import SingletonTransfer.Ramsey.FaceSeed
public import SingletonTransfer.Ramsey.PartiteConstruction
public import SingletonTransfer.Ramsey.FiniteSets
public import Mathlib.Data.Sigma.Order
public import Mathlib.Data.Fintype.Sort

/-!
# Ordered Ramsey extensions for one partial face color

Place a disjoint copy of the prescribed coloring above every increasing
choice of base parts. The partite construction makes a marked face's new
label depend only on its part set; ordinary finite Ramsey then selects a
copy whose marked faces all have one label. Ordering the final vertices by
their base parts turns this into an ordered embedding on finite ordinals.
-/

@[expose] public section

namespace SingletonTransfer.Ramsey

open Partite

universe u v w

private theorem faceMap_inverse {A : Type u} {B : Type v} {d : ℕ}
    (e : A ≃ B) (s : Face d A) :
    Face.map e.symm.toEmbedding (Face.map e.toEmbedding s) = s := by
  rw [Face.map_comp]
  have he : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl A := by
    ext a
    exact e.symm_apply_apply a
  rw [he, Face.map_refl]

private theorem exists_ordered_face_ramsey_zero {b : ℕ} {C : Type u}
    (B : Face 0 (Fin b) → Option C) (c : C)
    (κ : Type v) :
    ∃ n : ℕ, ∃ D : Face 0 (Fin n) → Option C,
      ∀ χ : Face 0 (Fin n) → κ,
        ∃ f : Fin b ↪o Fin n,
          (∀ s, D (Face.map f.toEmbedding s) = B s) ∧
          ∃ a : κ, ∀ s, B s = some c → χ (Face.map f.toEmbedding s) = a := by
  let z : Face 0 (Fin b) := ⟨∅, rfl⟩
  refine ⟨b, B, ?_⟩
  intro χ
  refine ⟨(OrderIso.refl (Fin b)).toOrderEmbedding, ?_, χ z, ?_⟩
  · intro s
    change B (Face.map (Function.Embedding.refl _) s) = B s
    rw [Face.map_refl]
  · intro s _hs
    change χ (Face.map (Function.Embedding.refl _) s) = χ z
    rw [Face.map_refl]
    congr 1
    apply Subtype.ext
    exact Finset.card_eq_zero.mp s.property

/-- The required structural Ramsey arrow for a single colored face. The
embedding preserves the full partial coloring, including uncolored faces. -/
theorem exists_ordered_face_ramsey {d b : ℕ} {C : Type u} [DecidableEq C]
    (B : Face d (Fin b) → Option C) (c : C)
    (κ : Type v) [Fintype κ] [Nonempty κ] :
    ∃ n : ℕ, ∃ D : Face d (Fin n) → Option C,
      ∀ χ : Face d (Fin n) → κ,
        ∃ f : Fin b ↪o Fin n,
          (∀ s, D (Face.map f.toEmbedding s) = B s) ∧
          ∃ a : κ, ∀ s, B s = some c → χ (Face.map f.toEmbedding s) = a := by
  classical
  by_cases hd : d = 0
  · subst d
    exact exists_ordered_face_ramsey_zero B c κ
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  obtain ⟨N, hN⟩ := exists_mono_faces d b κ
  let P := seedStructure (N := N) B
  obtain ⟨W, hW, Q, hQ⟩ := exists_projection_canonical_extension κ P c
  let : ∀ i, Fintype (W i) := hW
  let : ∀ i, LinearOrder (W i) := fun i =>
    LinearOrder.lift' (Fintype.equivFin (W i)) (Fintype.equivFin (W i)).injective
  let n := Fintype.card (Σ i, W i)
  let q : Fin n ≃o Lex (Σ i, W i) := Fintype.orderIsoFinOfCardEq _ rfl
  let r : (Σ i, W i) ≃ Fin n :=
    (toLex : (Σ i, W i) ≃ Lex (Σ i, W i)).trans q.symm.toEquiv
  let D : Face d (Fin n) → Option C :=
    fun s => toFaceColouring Q (Face.map r.symm.toEmbedding s)
  refine ⟨n, D, ?_⟩
  intro χ
  let χ' : Face d (Σ i, W i) → κ := fun s => χ (Face.map r.toEmbedding s)
  obtain ⟨e, a, ha⟩ := hQ (fun s x => χ' (tupleFace s x))
  obtain ⟨p, a₀, hp⟩ := hN a
  let g : Fin b ↪ (Σ i, W i) := (seedCopy p).trans (totalMap e.maps)
  have hg : StrictMono (fun j => r (g j)) := by
    intro i j hij
    change q.symm (toLex (g i)) < q.symm (toLex (g j))
    apply q.symm.strictMono
    exact Sigma.Lex.left _ _ (p.strictMono hij)
  let f : Fin b ↪o Fin n := OrderEmbedding.ofStrictMono _ hg
  have hf (s : Face d (Fin b)) : Face.map f.toEmbedding s =
      Face.map r.toEmbedding
        (Face.map (totalMap e.maps) (Face.map (seedCopy p) s)) := by
    rw [Face.map_comp, Face.map_comp]
    congr 1
  refine ⟨f, ?_, a₀, ?_⟩
  · intro s
    change toFaceColouring Q (Face.map r.symm.toEmbedding (Face.map f.toEmbedding s)) = B s
    rw [hf s, faceMap_inverse r, e.map_faceColour]
    exact seedStructure_copy hdpos B p s
  · intro s hs
    obtain ⟨x, hx⟩ := exists_tupleFace_of_projection (seedCopy p) p.toEmbedding
      (seedCopy_fst p) s
    have hxc : P.colour (Face.map p.toEmbedding s) x = some c := by
      rw [← toFaceColouring_tupleFace, hx]
      exact (seedStructure_copy hdpos B p s).trans hs
    rw [hf s]
    change χ' (Face.map (totalMap e.maps) (Face.map (seedCopy p) s)) = a₀
    rw [← hx, tupleFace_map]
    exact (ha (Face.map p.toEmbedding s) x hxc).trans (hp s)

end SingletonTransfer.Ramsey
