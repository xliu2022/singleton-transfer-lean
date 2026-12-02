module

public import SingletonTransfer.Constructions.EffectiveDirectedTree

/-! An executable normalization of a nonempty finite directed family, retaining
every old vertex and adding only explicitly labelled isolated vertices. -/

@[expose] public section

namespace SingletonTransfer

structure FiniteVariableDirectedFamily where
  size : ℕ
  size_pos : 0 < size
  order : Fin size → ℕ
  order_pos : ∀ i, 0 < order i
  relation : ∀ i, Palette 3 (Fin (order i))
  rainbow : ∀ i, (relation i).Rainbow
  has_tuple : ∀ i, (relation i).tuples.Nonempty

namespace FiniteVariableDirectedFamily

open Palette
open scoped BigOperators

def totalOrder (F : FiniteVariableDirectedFamily) : ℕ := ∑ i, F.order i

theorem order_le_totalOrder (F : FiniteVariableDirectedFamily) (i : Fin F.size) :
    F.order i ≤ F.totalOrder :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem totalOrder_pos (F : FiniteVariableDirectedFamily) : 0 < F.totalOrder :=
  (F.order_pos ⟨0,F.size_pos⟩).trans_le (F.order_le_totalOrder _)

def inclusion (F : FiniteVariableDirectedFamily) (i : Fin F.size) :
    Fin (F.order i) ↪ Fin F.totalOrder :=
  ⟨Fin.castLE (F.order_le_totalOrder i),Fin.castLE_injective _⟩

def retraction (F : FiniteVariableDirectedFamily) (i : Fin F.size)
    (v : Fin F.totalOrder) : Fin (F.order i) :=
  if hv : v.val < F.order i then ⟨v.val,hv⟩ else ⟨0,F.order_pos i⟩

@[simp] theorem retraction_inclusion (F : FiniteVariableDirectedFamily)
    (i : Fin F.size) (v : Fin (F.order i)) : F.retraction i (F.inclusion i v) = v := by
  simp [retraction,inclusion,v.isLt]

def normalize (F : FiniteVariableDirectedFamily) : FiniteDirectedFamily where
  size := F.size
  order := F.totalOrder
  size_pos := F.size_pos
  order_pos := F.totalOrder_pos
  relation i := (F.relation i).image (F.inclusion i)
  rainbow i := (F.rainbow i).image (F.inclusion i).injective
  has_tuple i := (F.has_tuple i).image _

def normalizeEmbedding (F : FiniteVariableDirectedFamily) (i : Fin F.size) :
    Embedding (F.relation i) (F.normalize.relation i) :=
  ⟨F.inclusion i,(F.inclusion i).injective,fun t ht => Palette.mem_image.mpr ⟨t,ht,rfl⟩⟩

def normalizeHomBack (F : FiniteVariableDirectedFamily) (i : Fin F.size) :
    Hom (F.normalize.relation i) (F.relation i) where
  toFun := F.retraction i
  map_tuple := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := Palette.mem_image.mp ht
    have he : F.retraction i ∘ (F.inclusion i ∘ s) = s := by
      funext j
      exact retraction_inclusion F i (s j)
    exact he.symm ▸ hs

end FiniteVariableDirectedFamily
end SingletonTransfer
