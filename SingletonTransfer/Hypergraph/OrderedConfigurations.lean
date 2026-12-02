module

public import SingletonTransfer.Hypergraph.Faces

/-! Increasing finite configurations and their distinguished pair positions. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

universe u v
attribute [local instance] Classical.propDecidable

namespace Face

variable {n : ℕ} {I : Type u} {J : Type v} [LinearOrder I] [LinearOrder J]

def ofOrderEmbedding (f : Fin n ↪o I) : Face n I :=
  ⟨Finset.univ.map f.toEmbedding, by simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

@[simp] theorem orderEmbOfFin_ofOrderEmbedding (f : Fin n ↪o I) :
    (ofOrderEmbedding f).val.orderEmbOfFin (ofOrderEmbedding f).property = f := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem map_ofOrderEmbedding (f : Fin n ↪o I) (g : I ↪o J) :
    Face.map g.toEmbedding (ofOrderEmbedding f) = ofOrderEmbedding (f.trans g) := by
  apply Subtype.ext
  exact Finset.map_map f.toEmbedding g.toEmbedding Finset.univ

end Face

namespace ObservationShape

variable {r : ℕ}

def externalSet (p : Face 2 (Fin (r+2))) : Finset (Fin (r+2)) := Finset.univ \ p.val

theorem card_externalSet (p : Face 2 (Fin (r+2))) : (externalSet p).card = r := by
  rw [externalSet, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin, p.property]
  omega

def external (p : Face 2 (Fin (r+2))) : Fin r ↪o Fin (r+2) :=
  (externalSet p).orderEmbOfFin (card_externalSet p)

theorem external_not_mem (p : Face 2 (Fin (r+2))) (i : Fin r) :
    external p i ∉ p.val :=
  (Finset.mem_sdiff.mp ((externalSet p).orderEmbOfFin_mem (card_externalSet p) i)).2

theorem external_surjective (p : Face 2 (Fin (r+2)))
    (i : Fin (r+2)) (hi : i ∉ p.val) : ∃ j, external p j = i := by
  have himem : i ∈ externalSet p := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
  let j := ((externalSet p).orderIsoOfFin (card_externalSet p)).symm ⟨i,himem⟩
  refine ⟨j, ?_⟩
  change (((externalSet p).orderIsoOfFin (card_externalSet p))
    (((externalSet p).orderIsoOfFin (card_externalSet p)).symm ⟨i,himem⟩)).val = i
  simp only [OrderIso.apply_symm_apply]

end ObservationShape
end SingletonTransfer
