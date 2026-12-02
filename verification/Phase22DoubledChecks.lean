module

public import SingletonTransfer.Regularity.DoubledDomains
public import SingletonTransfer.Regularity.DoubledProducts

/-! Kernel checks for shared faces, duplicated outside factors, and exact counts. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase22DoubledChecks

open scoped BigOperators
open LocalVertices PartiteComplex

attribute [local instance] Classical.propDecidable

variable {I : Type} [Fintype I] [LinearOrder I] {V : I → Type}
  [∀ i, Fintype (V i)]

-- Every coordinate is shared, so no outside multiplicity remains.
example : Fintype.card (∀ j : DoubleIndex (Finset.univ : Finset I),
    V (doubledType Finset.univ j)) = Fintype.card (∀ i, V i) := by
  rw [Fintype.card_congr (doubledAssignmentEquiv (V := V) Finset.univ), Fintype.card_prod]
  simp

-- No coordinate is shared, so the complete volume is squared.
example : Fintype.card (∀ j : DoubleIndex (∅ : Finset I),
    V (doubledType ∅ j)) = Fintype.card (∀ i, V i) ^ 2 := by
  rw [card_doubled_assignments]
  simp

-- An empty pattern still counts all isolated outside choices twice.
example (X : Finset I) (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) :
    (globalDomain (pullbackRelations (doubledType X) R) (doubledFaces X ∅)).card =
      Fintype.card (LocalVertices V X) *
        Fintype.card (LocalVertices V (Finset.univ \ X)) ^ 2 := by
  simp only [doubledFaces, Finset.image_empty, Finset.union_self, globalDomain_empty,
    Finset.card_univ]
  exact card_doubled_assignments X

-- A shared face occurs once in the doubled pattern.
example (X Y : Finset I) (hYX : Y ⊆ X) :
    doubledFaces X {Y} = {Y.image (leftCopy X)} := by
  have h := (image_left_eq_right_iff X Y Y).mpr ⟨rfl, hYX⟩
  simp only [doubledFaces, Finset.image_singleton, ← h, Finset.union_self]

-- A face meeting the outside has two distinct copies.
example (X Y : Finset I) (hYX : ¬ Y ⊆ X) : (doubledFaces X {Y}).card = 2 := by
  have h : Y.image (leftCopy X) ≠ Y.image (rightCopy X) := by
    intro heq
    exact hYX ((image_left_eq_right_iff X Y Y).mp heq).2
  simp [doubledFaces, h]

-- Shared density 1/2 and outside density 1/3 give (1/2)(1/3)^2.
example :
    (∏ Z ∈ doubledFaces ({0} : Finset (Fin 2)) {{0}, {1}},
      (if 0 ∈ Z.image (doubledType ({0} : Finset (Fin 2))) then (1 / 2 : ℝ)
       else 1 / 3)) = 1 / 18 := by
  have hs : ({{0}, {1}} : Finset (Finset (Fin 2))).filter
      (fun Y => Y ⊆ {0}) = {{0}} := by decide
  have ho : ({{0}, {1}} : Finset (Finset (Fin 2))).filter
      (fun Y => ¬ Y ⊆ {0}) = {{1}} := by decide
  calc
    _ = (∏ Y ∈ ({{0}, {1}} : Finset (Finset (Fin 2))).filter (fun Y => Y ⊆ {0}),
        if 0 ∈ Y then (1 / 2 : ℝ) else 1 / 3) *
        (∏ Y ∈ ({{0}, {1}} : Finset (Finset (Fin 2))).filter (fun Y => ¬ Y ⊆ {0}),
          if 0 ∈ Y then (1 / 2 : ℝ) else 1 / 3) ^ 2 :=
      prod_doubledFaces ({0} : Finset (Fin 2)) {{0}, {1}} _
    _ = 1 / 18 := by rw [hs, ho]; norm_num

-- No original assignment gives no doubled assignment, even with empty clusters.
example (X : Finset I) :
    doubledAssignmentDomain (∅ : Finset (∀ i, V i)) X = ∅ := by
  ext a
  simp

-- Exact intersection counting keeps diagonal outside pairs.
example (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (H : Finset (Finset I)) (X : Finset I) :
    ((globalDomain (pullbackRelations (doubledType X) R) (doubledFaces X H)).card : ℝ) =
      ∑ b : LocalVertices V (Finset.univ \ X),
        ∑ c : LocalVertices V (Finset.univ \ X),
          ((fiber (globalDomain R H) X b ∩ fiber (globalDomain R H) X c).card : ℝ) :=
  cast_card_globalDomain_doubled R H X

end SingletonTransfer.Regularity.Phase22DoubledChecks
