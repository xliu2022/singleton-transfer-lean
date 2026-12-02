module

public import SingletonTransfer.Regularity.RankColourApproximation

/-!
# Recovering an actual hierarchy from its prefix and top labels

Truncation together with the actual top label functions recovers the
original hierarchy exactly. Exact equitability can therefore be proved
from an equitable prefix and the exact new-rank fibre sizes, even when
the hierarchy was produced by an existential construction.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v} {r : ℕ} {a : ℕ → ℕ}

/-- A prefix and the actual top labels recover the same hierarchy. -/
theorem Labeling.extend_truncate_topLabel (P : Labeling V (r + 1) a) :
    (P.truncate (Nat.le_succ r)).extend P.topLabel = P := by
  have hlabel : ((P.truncate (Nat.le_succ r)).extend P.topLabel).label = P.label := by
    funext X x
    have hX := (mem_completeFaces (r + 1) X.val).mp X.property
    by_cases hlow : X.val.card ≤ r
    · let Y : ↥(completeFaces (I := I) r) :=
        ⟨X.val, (mem_completeFaces r X.val).mpr ⟨hX.1, hlow⟩⟩
      change ((P.truncate (Nat.le_succ r)).extend P.topLabel).label
        (rankFaceIncl (Nat.le_succ r) Y) x = P.label (rankFaceIncl (Nat.le_succ r) Y) x
      rw [label_extend_lower, label_truncate]
    · have hcard : X.val.card = r + 1 := by omega
      let e : Face (r + 1) I := ⟨X.val, hcard⟩
      change ((P.truncate (Nat.le_succ r)).extend P.topLabel).label (topFace e) x =
        P.label (topFace e) x
      rw [label_extend_top]
      apply Fin.ext
      rfl
  cases P
  exact congrArg Labeling.mk hlabel

variable [∀ i, Fintype (V i)]

/-- Exact new-rank fibre sizes and exact prefix equitability give full
hierarchy equitability for the same actual hierarchy. -/
theorem EquitableCells.of_truncate_and_top_sizes (P : Labeling V (r + 1) a)
    (hprefix : EquitableCells (P.truncate (Nat.le_succ r)))
    (hnew : ∀ p : Profile I r a, ∀ e : Face (r + 1) I, ∀ j : Fin (a (r + 1)),
      ((relation (P.truncate (Nat.le_succ r)) p e.val).filter
        (fun x => P.topLabel e x = j)).card =
          equitableTarget (relation (P.truncate (Nat.le_succ r)) p e.val).card (a (r + 1)) j) :
    EquitableCells P := by
  have h := EquitableCells.extend (P.truncate (Nat.le_succ r)) P.topLabel hprefix hnew
  simpa only [P.extend_truncate_topLabel] using h

end SingletonTransfer.Regularity.ComplexPartition
