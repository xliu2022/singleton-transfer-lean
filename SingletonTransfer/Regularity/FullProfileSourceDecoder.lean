module

public import SingletonTransfer.Regularity.LocalTopProfileRead
public import SingletonTransfer.Regularity.RankTruncation

/-!
# One coherent profile contains the boundary and the top source label

A terminal rank extension decodes a source from its lower boundary and
its new label. Both pieces are read from the same full local profile,
so this also provides the decoder used by the next rank's actual repair.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open LocalVertices

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  {r : ℕ} {a : ℕ → ℕ} {C : Type w}

/-- Combine a boundary-and-top decoder into one full-profile decoder. -/
def fullProfileSourceDecoder
    (decode : ∀ e : Face (r + 1) I, Profile e.val r a → Fin (a (r + 1)) → C)
    (e : Face (r + 1) I) (p : Profile e.val (r + 1) a) : C :=
  decode e (truncateProfile p (Nat.le_succ r))
    (readLocalTop e.val p e (Finset.Subset.refl _))

/-- The decoder reads precisely the actual preserved lower hierarchy and
the actual top label of this same assignment. -/
theorem fullProfileSourceDecoder_ofAssignment
    (P : Labeling V r a) (Q : Labeling V (r + 1) a)
    (htrunc : Q.truncate (Nat.le_succ r) = P)
    (decode : ∀ e : Face (r + 1) I, Profile e.val r a → Fin (a (r + 1)) → C)
    (e : Face (r + 1) I) (x : LocalVertices V e.val) :
    fullProfileSourceDecoder decode e (ofAssignment (Q.restrict e.val) x) =
      decode e (ofAssignment (P.restrict e.val) x) (Q.topLabel e x) := by
  subst P
  unfold fullProfileSourceDecoder
  rw [readLocalTop_ofAssignment]
  rfl

end SingletonTransfer.Regularity.ComplexPartition
