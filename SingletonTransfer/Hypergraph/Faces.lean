module

public import SingletonTransfer.Hypergraph.Uniform
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset

/-!
# Finite faces and vertex-deletion tuples

`Face d V` contains every `d`-element subset of the ambient vertex type.
On an ordered `k`-set, the `i`th face deletes its `i`th smallest vertex.
Order embeddings preserve this tuple exactly, including its coordinates.
-/

@[expose] public section

namespace SingletonTransfer

universe u v w

/-- All faces of the prescribed size, including faces outside graph edges. -/
abbrev Face (d : ℕ) (V : Type u) := {s : Finset V // s.card = d}

namespace Face

variable {d : ℕ} {V : Type u} {W : Type v} {U : Type w}

/-- An injective vertex map induces an injective map of all faces. -/
def map (f : V ↪ W) : Face d V ↪ Face d W where
  toFun s := ⟨s.val.map f, by rw [Finset.card_map, s.property]⟩
  inj' := by
    intro s t h
    apply Subtype.ext
    exact Finset.map_injective f (congrArg Subtype.val h)

@[simp] theorem map_val (f : V ↪ W) (s : Face d V) :
    (map f s).val = s.val.map f := rfl

@[simp] theorem map_refl (s : Face d V) : map (Function.Embedding.refl V) s = s := by
  apply Subtype.ext
  exact Finset.map_refl

@[simp] theorem map_comp (f : V ↪ W) (g : W ↪ U) (s : Face d V) :
    map g (map f s) = map (f.trans g) s := by
  apply Subtype.ext
  exact Finset.map_map f g s.val

/-- The finite face type has the usual binomial size. -/
theorem card [Fintype V] : Fintype.card (Face d V) = (Fintype.card V).choose d := by
  classical
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun s : Finset V => s.card = d) =
      (Finset.univ : Finset V).powersetCard d := by
    ext s
    simp
  rw [h, Finset.card_powersetCard, Finset.card_univ]

end Face

namespace KGraph

variable {k : ℕ} {V : Type u} {W : Type v}
  [LinearOrder V] [LinearOrder W]

/-- Delete successive vertices in increasing order. -/
def faceTuple (e : Finset V) (he : e.card = k) : Fin k → Face (k - 1) V :=
  fun i => ⟨e.erase (e.orderEmbOfFin he i), by
    rw [Finset.card_erase_of_mem (e.orderEmbOfFin_mem he i), he]⟩

@[simp] theorem faceTuple_val (e : Finset V) (he : e.card = k) (i : Fin k) :
    (faceTuple e he i).val = e.erase (e.orderEmbOfFin he i) := rfl

theorem faceTuple_subset (e : Finset V) (he : e.card = k) (i : Fin k) :
    (faceTuple e he i).val ⊆ e := Finset.erase_subset _ _

theorem faceTuple_congr {e e' : Finset V} (h : e = e')
    (he : e.card = k) (he' : e'.card = k) : faceTuple e he = faceTuple e' he' := by
  cases h
  rfl

/-- Different deleted vertices give different faces. -/
theorem faceTuple_injective (e : Finset V) (he : e.card = k) :
    Function.Injective (faceTuple e he) := by
  intro i j hij
  apply (e.orderEmbOfFin he).injective
  by_contra hne
  have hmem : e.orderEmbOfFin he i ∈ (faceTuple e he j).val :=
    Finset.mem_erase.mpr ⟨hne, e.orderEmbOfFin_mem he i⟩
  rw [← hij] at hmem
  exact Finset.notMem_erase _ _ hmem

/-- Every face of size `k-1` contained in the edge occurs in its deletion tuple. -/
theorem faceTuple_surjective (e : Finset V) (he : e.card = k) (hk : 0 < k)
    (s : Face (k - 1) V) (hs : s.val ⊆ e) : ∃ i, faceTuple e he i = s := by
  obtain ⟨v, hvs, hinsert⟩ := Finset.exists_eq_insert_iff.mpr
    (show s.val ⊆ e ∧ s.val.card + 1 = e.card from
      ⟨hs, by rw [s.property, he]; omega⟩)
  have hv : v ∈ e := hinsert ▸ Finset.mem_insert_self v s.val
  let i := (e.orderIsoOfFin he).symm ⟨v, hv⟩
  have hi : e.orderEmbOfFin he i = v := by
    change ((e.orderIsoOfFin he) ((e.orderIsoOfFin he).symm ⟨v, hv⟩)).val = v
    simp
  refine ⟨i, Subtype.ext ?_⟩
  change e.erase (e.orderEmbOfFin he i) = s.val
  rw [hi, ← hinsert, Finset.erase_insert hvs]

/-- Increasing enumeration commutes with an order-preserving vertex map. -/
theorem orderEmbOfFin_map (e : Finset V) (he : e.card = k) (f : V ↪o W) :
    (e.map f.toEmbedding).orderEmbOfFin (by rw [Finset.card_map, he]) =
      (e.orderEmbOfFin he).trans f := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  exact Finset.mem_map.mpr ⟨e.orderEmbOfFin he i, e.orderEmbOfFin_mem he i, rfl⟩

/-- Mapping all faces preserves vertex-deletion order exactly. -/
theorem faceTuple_map (e : Finset V) (he : e.card = k) (f : V ↪o W) :
    Face.map f.toEmbedding ∘ faceTuple e he =
      faceTuple (e.map f.toEmbedding) (by rw [Finset.card_map, he]) := by
  funext i
  apply Subtype.ext
  simp only [Function.comp_apply, Face.map_val, faceTuple_val, Finset.map_erase]
  rw [orderEmbOfFin_map e he f]
  rfl

/-- The equivalent form for the graph homomorphism convention using images. -/
theorem faceTuple_image (e : Finset V) (he : e.card = k) (f : V ↪o W) :
    Face.map f.toEmbedding ∘ faceTuple e he =
      faceTuple (e.image f) (by rw [Finset.card_image_of_injective _ f.injective, he]) := by
  have hmap : e.map f.toEmbedding = e.image f := by
    rw [Finset.map_eq_image, RelEmbedding.coe_toEmbedding]
  exact (faceTuple_map e he f).trans (faceTuple_congr hmap _ _)

end KGraph

end SingletonTransfer
