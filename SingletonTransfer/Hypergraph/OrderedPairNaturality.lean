module

public import SingletonTransfer.Hypergraph.OrderedPair

/-! Ordered pair coordinates and gaps commute with increasing embeddings. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Face

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {J : Type v} [LinearOrder I] [LinearOrder J]

theorem pair_orderEmb_map (p : Face 2 I) (f : I ↪o J) :
    (Face.map f.toEmbedding p).val.orderEmbOfFin (Face.map f.toEmbedding p).property =
      (p.val.orderEmbOfFin p.property).trans f := KGraph.orderEmbOfFin_map p.val p.property f

@[simp] theorem lower_map (p : Face 2 I) (f : I ↪o J) :
    (Face.map f.toEmbedding p).lower = f p.lower := by
  unfold lower
  rw [pair_orderEmb_map]
  rfl

@[simp] theorem upper_map (p : Face 2 I) (f : I ↪o J) :
    (Face.map f.toEmbedding p).upper = f p.upper := by
  unfold upper
  rw [pair_orderEmb_map]
  rfl

theorem InGap.map {p : Face 2 I} {g : Fin 3} {x : I} (hx : p.InGap g x) (f : I ↪o J) :
    (Face.map f.toEmbedding p).InGap g (f x) := by
  constructor
  · intro i hi
    rw [pair_orderEmb_map]
    exact f.strictMono (hx.1 i hi)
  · intro i hi
    rw [pair_orderEmb_map]
    exact f.strictMono (hx.2 i hi)

theorem singleShape_val (g : Fin 3) : (singleShape g).val = Finset.univ.erase g := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne g j, Finset.mem_univ _⟩
  · rw [(singleShape g).property]
    simp only [Finset.card_erase_of_mem (Finset.mem_univ g), Finset.card_univ, Fintype.card_fin]
    omega

theorem faceTuple_eq_map_singleShape (e : Face 3 I) (i : Fin 3) :
    KGraph.faceTuple e.val e.property i =
      Face.map (e.val.orderEmbOfFin e.property).toEmbedding (singleShape i) := by
  apply Subtype.ext
  rw [KGraph.faceTuple_val, Face.map_val, singleShape_val, Finset.map_erase,
    Finset.map_orderEmbOfFin_univ]
  ext v
  simp only [Finset.mem_erase, RelEmbedding.coe_toEmbedding]

theorem singleShape_inGap (i : Fin 3) : (singleShape i).InGap i i := by
  have he : (singleShape i).val.orderEmbOfFin (singleShape i).property =
      Fin.succAboveOrderEmb i := orderEmbOfFin_ofOrderEmbedding _
  constructor
  · intro j hj
    rw [he]
    simpa only [Fin.coe_succAboveOrderEmb, Fin.succAbove_lt_iff_castSucc_lt] using hj
  · intro j hj
    rw [he]
    simpa only [Fin.coe_succAboveOrderEmb, Fin.lt_succAbove_iff_le_castSucc] using hj

theorem faceTuple_inGap (e : Face 3 I) (i : Fin 3) :
    (KGraph.faceTuple e.val e.property i).InGap i (e.val.orderEmbOfFin e.property i) := by
  rw [faceTuple_eq_map_singleShape]
  exact (singleShape_inGap i).map (e.val.orderEmbOfFin e.property)

end SingletonTransfer.Face
