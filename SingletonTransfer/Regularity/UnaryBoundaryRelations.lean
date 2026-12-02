module

public import SingletonTransfer.Regularity.SelectedHierarchyRelations

/-!
# Whole boundaries above a unique unary label

When the unary alphabet has one element, every rank-one relation is the
entire local assignment space. This applies on arbitrary faces, not only
singletons, and lets an actual pair construction start without a supplied
balanced lower hierarchy.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] {a : ℕ → ℕ}

/-- Every local boundary of a rank-one hierarchy with one unary label is
the whole local assignment space. -/
theorem relation_rankOne_eq_univ (P : Labeling V 1 a) (ha1 : a 1 = 1)
    (p : Profile I 1 a) (X : Finset I) : relation P p X = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true, mem_relation]
  intro Y hYX
  have hY := (mem_completeFaces 1 Y.val).mp Y.property
  have hcard : Y.val.card = 1 := by omega
  have hleft := (P.label Y (LocalVertices.restrict hYX x)).isLt
  apply Fin.ext
  have hright := (p Y).isLt
  have haY : a Y.val.card = 1 := by rw [hcard, ha1]
  have hleft' := hleft.trans_le haY.le
  have hright' := hright.trans_le haY.le
  omega

/-- The rank-two independent profile count has one factor for each pair. -/
theorem card_profile_rankTwo (I : Type u) [Fintype I]
    (a : ℕ → ℕ) (ha1 : a 1 = 1) :
    Fintype.card (Profile I 2 a) = a 2 ^ (Fintype.card I).choose 2 := by
  rw [card_profile_from_two I 2 a ha1]
  simp

end SingletonTransfer.Regularity.ComplexPartition
