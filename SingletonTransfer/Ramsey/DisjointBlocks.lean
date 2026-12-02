module

public import SingletonTransfer.Hypergraph.Faces
public import Mathlib.Data.Sigma.Order

/-!
# Disjoint ordered blocks of partially coloured faces

Positive-dimensional faces in different blocks are disjoint as objects.
The lexicographically ordered disjoint vertex union therefore extends all
block colourings consistently, assigning `none` to every crossing face.
-/

@[expose] public section

namespace SingletonTransfer.Ramsey

universe u v

/-- A finite family of partial face colourings embeds into a common ordered
vertex set, with every face outside the blocks left uncoloured. -/
theorem exists_disjoint_blocks_with_cross_faces (d : ℕ) (hd : 0 < d)
    {J : Type u} [Fintype J] {C : Type v} (n : J → ℕ)
    (B : ∀ j, Face d (Fin (n j)) → Option C) :
    ∃ b : ℕ, ∃ U : Face d (Fin b) → Option C,
      ∃ e : ∀ j, Fin (n j) ↪o Fin b,
        (∀ j s, U (Face.map (e j).toEmbedding s) = B j s) ∧
        (∀ s, (∀ j t, Face.map (e j).toEmbedding t ≠ s) → U s = none) := by
  classical
  let ij := Fintype.equivFin J
  let : LinearOrder J := LinearOrder.lift' ij ij.injective
  let V := Σₗ j, Fin (n j)
  let block (j : J) : Fin (n j) ↪o V :=
    OrderEmbedding.ofStrictMono (fun x => toLex (⟨j, x⟩ : Σ j, Fin (n j)))
      (by
        intro x y hxy
        exact Sigma.Lex.right _ _ hxy)
  let f : (Σ j, Face d (Fin (n j))) → Face d V :=
    fun s => Face.map (block s.1).toEmbedding s.2
  have hf : Function.Injective f := by
    rintro ⟨j, s⟩ ⟨j', t⟩ hst
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.val.card by rw [s.property]; exact hd)
    have hmem : block j x ∈ (f ⟨j, s⟩).val :=
      Finset.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hst] at hmem
    obtain ⟨y, _hy, hxy⟩ := Finset.mem_map.mp hmem
    have hj : j' = j := congrArg (fun z : V => (ofLex z).1) hxy
    cases hj
    exact congrArg (Sigma.mk j) ((Face.map (block j).toEmbedding).injective hst)
  let eV : V ≃o Fin (Fintype.card V) :=
    (Fintype.orderIsoFinOfCardEq V rfl).symm
  let e (j : J) : Fin (n j) ↪o Fin (Fintype.card V) := (block j).trans eV.toOrderEmbedding
  let q : (Σ j, Face d (Fin (n j))) → Face d (Fin (Fintype.card V)) :=
    fun s => Face.map (e s.1).toEmbedding s.2
  have hq : Function.Injective q := by
    intro s t hst
    apply hf
    apply (Face.map eV.toEmbedding).injective
    calc
      Face.map eV.toEmbedding (f s) = q s := Face.map_comp _ _ _
      _ = q t := hst
      _ = Face.map eV.toEmbedding (f t) := (Face.map_comp _ _ _).symm
  let U : Face d (Fin (Fintype.card V)) → Option C :=
    Function.extend q (fun s => B s.1 s.2) (fun _ => none)
  refine ⟨Fintype.card V, U, e, ?_, ?_⟩
  · intro j s
    exact hq.extend_apply _ _ ⟨j, s⟩
  · intro s hs
    apply Function.extend_apply'
    rintro ⟨⟨j, t⟩, h⟩
    exact hs j t h

/-- The common finite ordered host contains every block with its exact
partial face colouring, including every occurrence of `none`. -/
theorem exists_disjoint_blocks (d : ℕ) (hd : 0 < d)
    {J : Type u} [Fintype J] {C : Type v} (n : J → ℕ)
    (B : ∀ j, Face d (Fin (n j)) → Option C) :
    ∃ b : ℕ, ∃ U : Face d (Fin b) → Option C,
      ∀ j, ∃ e : Fin (n j) ↪o Fin b,
        ∀ s, U (Face.map e.toEmbedding s) = B j s := by
  obtain ⟨b, U, e, hblocks, _hcross⟩ := exists_disjoint_blocks_with_cross_faces d hd n B
  exact ⟨b, U, fun j => ⟨e j, hblocks j⟩⟩

end SingletonTransfer.Ramsey
