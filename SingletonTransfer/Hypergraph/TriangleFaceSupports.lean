module

public import SingletonTransfer.Hypergraph.Faces
public import Mathlib.Data.Finset.Card

/-! The pair supports of distinct triangles intersect in at most one variable. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Face

universe u
attribute [local instance] Classical.propDecidable
variable {V : Type u} [LinearOrder V]

def triangleSupport (e : Face 3 V) : Finset (Face 2 V) :=
  Finset.univ.map ⟨KGraph.faceTuple e.val e.property,KGraph.faceTuple_injective _ _⟩

@[simp] theorem mem_triangleSupport (e : Face 3 V) (p : Face 2 V) :
    p ∈ triangleSupport e ↔ p.val ⊆ e.val := by
  constructor
  · intro hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact KGraph.faceTuple_subset e.val e.property i
  · intro hp
    obtain ⟨i,hi⟩ := KGraph.faceTuple_surjective e.val e.property (by decide) p hp
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩

def triangleSupportEquiv (e : Face 3 V) : Fin 3 ≃ triangleSupport e :=
  Equiv.ofBijective (fun i => ⟨KGraph.faceTuple e.val e.property i,
    (mem_triangleSupport e _).mpr (KGraph.faceTuple_subset e.val e.property i)⟩) (by
      constructor
      · intro i j h
        exact KGraph.faceTuple_injective _ _ (congrArg Subtype.val h)
      · intro p
        obtain ⟨i,hi⟩ := KGraph.faceTuple_surjective e.val e.property (by decide) p.val
          ((mem_triangleSupport e p.val).mp p.property)
        exact ⟨i,Subtype.ext hi⟩)

@[simp] theorem triangleSupportEquiv_val (e : Face 3 V) (i : Fin 3) :
    (triangleSupportEquiv e i).val = KGraph.faceTuple e.val e.property i := rfl

theorem triangleSupport_nonempty (e : Face 3 V) : (triangleSupport e).Nonempty :=
  ⟨KGraph.faceTuple e.val e.property 0,
    (mem_triangleSupport e _).mpr (KGraph.faceTuple_subset e.val e.property 0)⟩

theorem triangleSupport_inter_card_le_one (e e' : Face 3 V) (hee' : e ≠ e') :
    (triangleSupport e ∩ triangleSupport e').card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  by_contra hpq
  have hp' := Finset.mem_inter.mp hp
  have hq' := Finset.mem_inter.mp hq
  have hpe := (mem_triangleSupport e p).mp hp'.1
  have hpe' := (mem_triangleSupport e' p).mp hp'.2
  have hqe := (mem_triangleSupport e q).mp hq'.1
  have hqe' := (mem_triangleSupport e' q).mp hq'.2
  have hthree : 3 ≤ (p.val ∪ q.val).card := by
    by_contra hn
    have hle : (p.val ∪ q.val).card ≤ 2 := by omega
    have hpU : p.val = p.val ∪ q.val := Finset.eq_of_subset_of_card_le
      Finset.subset_union_left (by simpa only [p.property] using hle)
    have hqU : q.val = p.val ∪ q.val := Finset.eq_of_subset_of_card_le
      Finset.subset_union_right (by simpa only [q.property] using hle)
    exact hpq (Subtype.ext (hpU.trans hqU.symm))
  have he : p.val ∪ q.val = e.val := Finset.eq_of_subset_of_card_le
    (Finset.union_subset hpe hqe) (by simpa only [e.property] using hthree)
  have he' : p.val ∪ q.val = e'.val := Finset.eq_of_subset_of_card_le
    (Finset.union_subset hpe' hqe') (by simpa only [e'.property] using hthree)
  exact hee' (Subtype.ext (he.symm.trans he'))

end SingletonTransfer.Face
