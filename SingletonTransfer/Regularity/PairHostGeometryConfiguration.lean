module

public import SingletonTransfer.Regularity.PairHostGeometry

/-!
# Three finite numerical coordinates of an actual geometric state

The finite scheduling box records the number of retained classes, pair
alphabet and outside alphabet. Vertex class orders are scheduled separately
backwards and are not part of this forward complexity vector.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PairHostGeometry

universe u v

variable {Host : Type v}

/-- The concrete finite configuration used in the size schedule. -/
def configuration (S : PairHostGeometry.{u, v} Host) (j : Fin 3) : ℕ :=
  if j = 0 then Fintype.card S.Index
  else if j = 1 then S.alphabet else Fintype.card S.Outside

@[simp] theorem configuration_zero (S : PairHostGeometry.{u, v} Host) :
    S.configuration 0 = Fintype.card S.Index := rfl

@[simp] theorem configuration_one (S : PairHostGeometry.{u, v} Host) :
    S.configuration 1 = S.alphabet := rfl

@[simp] theorem configuration_two (S : PairHostGeometry.{u, v} Host) :
    S.configuration 2 = Fintype.card S.Outside := rfl

theorem configuration_le_complexity (S : PairHostGeometry.{u, v} Host) (j : Fin 3) :
    S.configuration j ≤ S.complexity := by
  fin_cases j
  · exact S.index_card_le_complexity
  · exact S.alphabet_le_complexity
  · exact S.outside_card_le_complexity

theorem configuration_le_of_complexity_le (S : PairHostGeometry.{u, v} Host)
    {t : ℕ} (ht : S.complexity ≤ t) : ∀ j, S.configuration j ≤ t :=
  fun j => (S.configuration_le_complexity j).trans ht

theorem complexity_le_of_configuration_le (S : PairHostGeometry.{u, v} Host)
    {t : ℕ} (ht : ∀ j, S.configuration j ≤ t) : S.complexity ≤ t :=
  max_le (ht 0) (max_le (ht 1) (ht 2))

@[simp] theorem max_one_configuration_zero (S : PairHostGeometry.{u, v} Host) :
    max 1 (S.configuration 0) = Fintype.card S.Index := max_eq_right S.index_pos

@[simp] theorem max_one_configuration_one (S : PairHostGeometry.{u, v} Host) :
    max 1 (S.configuration 1) = S.alphabet := max_eq_right S.alphabet_pos

end SingletonTransfer.Regularity.PairHostGeometry
