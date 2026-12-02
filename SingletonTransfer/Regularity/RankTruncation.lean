module

public import SingletonTransfer.Regularity.ComplexProfileRestriction

/-!
# Truncating actual label hierarchies by rank

Discarding higher-rank labels keeps every lower label and every lower
actual relation unchanged. The same operation on independent profiles
commutes with taking the profile of an actual assignment.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  {r s : ℕ} {a : ℕ → ℕ}

/-- The empty hierarchy retains the whole vertex system and no face labels. -/
def Labeling.rankZero (V : I → Type v) (a : ℕ → ℕ) : Labeling V 0 a where
  label X := False.elim (by
    have h := ((mem_completeFaces 0 X.val).mp X.property).1
    have h' := ((mem_completeFaces 0 X.val).mp X.property).2
    omega)

/-- The unary hierarchy gives every vertex the unique unary label. -/
def Labeling.rankOne (V : I → Type v) (ha1 : a 1 = 1) : Labeling V 1 a where
  label X _ := ⟨0, by
    have h := (mem_completeFaces 1 X.val).mp X.property
    have hcard : X.val.card = 1 := by omega
    rw [hcard, ha1]
    omega⟩

/-- Inclusion of the selected faces of a smaller rank. -/
def rankFaceIncl (h : r ≤ s) :
    ↥(completeFaces (I := I) r) ↪ ↥(completeFaces (I := I) s) where
  toFun X := ⟨X.val, completeFaces_mono h X.property⟩
  inj' := by
    intro X Y hXY
    exact Subtype.ext (congrArg (fun Z : ↥(completeFaces (I := I) s) => Z.val) hXY)

@[simp] theorem rankFaceIncl_val (h : r ≤ s) (X : ↥(completeFaces (I := I) r)) :
    (rankFaceIncl h X).val = X.val := rfl

/-- Retain exactly the label functions through the smaller rank. -/
def Labeling.truncate (P : Labeling V s a) (h : r ≤ s) : Labeling V r a where
  label X := P.label (rankFaceIncl h X)

/-- Restrict an independent profile to its lower-rank labels. -/
def truncateProfile (p : Profile I s a) (h : r ≤ s) : Profile I r a :=
  fun X => p (rankFaceIncl h X)

@[simp] theorem label_truncate (P : Labeling V s a) (h : r ≤ s)
    (X : ↥(completeFaces (I := I) r)) (x : LocalVertices V X.val) :
    (P.truncate h).label X x = P.label (rankFaceIncl h X) x := rfl

@[simp] theorem truncateProfile_apply (p : Profile I s a) (h : r ≤ s)
    (X : ↥(completeFaces (I := I) r)) :
    truncateProfile p h X = p (rankFaceIncl h X) := rfl

@[simp] theorem ofAssignment_truncate (P : Labeling V s a) (h : r ≤ s)
    (x : ∀ i, V i) :
    ofAssignment (P.truncate h) x = truncateProfile (ofAssignment P x) h := rfl

@[simp] theorem Labeling.truncate_refl (P : Labeling V s a) :
    P.truncate (le_refl s) = P := by
  cases P
  rfl

@[simp] theorem truncateProfile_refl (p : Profile I s a) :
    truncateProfile p (le_refl s) = p := rfl

theorem Labeling.truncate_trans {t : ℕ} (P : Labeling V s a)
    (hrs : r ≤ s) (htr : t ≤ r) :
    (P.truncate hrs).truncate htr = P.truncate (htr.trans hrs) := rfl

theorem truncateProfile_trans {t : ℕ} (p : Profile I s a)
    (hrs : r ≤ s) (htr : t ≤ r) :
    truncateProfile (truncateProfile p hrs) htr = truncateProfile p (htr.trans hrs) := rfl

variable [∀ i, Fintype (V i)]

/-- Truncation does not change any actual relation on a retained face. -/
theorem relation_truncate (P : Labeling V s a) (p : Profile I s a)
    (h : r ≤ s) (X : Finset I) (hX : X.card ≤ r) :
    relation (P.truncate h) (truncateProfile p h) X = relation P p X := by
  ext x
  rw [mem_relation, mem_relation]
  constructor
  · intro hx Y hYX
    let Z : ↥(completeFaces (I := I) r) := ⟨Y.val,
      (mem_completeFaces r Y.val).mpr
        ⟨((mem_completeFaces s Y.val).mp Y.property).1,
          (Finset.card_le_card hYX).trans hX⟩⟩
    exact hx Z hYX
  · intro hx Y hYX
    exact hx (rankFaceIncl h Y) hYX

/-- Lower boundaries only use strictly smaller faces, so one additional
rank can be retained without changing their actual sets. -/
theorem lowerDomain_truncate (P : Labeling V s a) (p : Profile I s a)
    (h : r ≤ s) (X : Finset I) (hX : X.card ≤ r + 1) :
    lowerDomain (relation (P.truncate h) (truncateProfile p h)) X =
      lowerDomain (relation P p) X := by
  ext x
  rw [mem_lowerDomain, mem_lowerDomain]
  constructor <;> intro hx Y hYX hY hcard
  · rw [← relation_truncate P p h Y (by omega)]
    exact hx Y hYX hY hcard
  · rw [relation_truncate P p h Y (by omega)]
    exact hx Y hYX hY hcard

/-- Above the selected ranks, all labels defining a relation are proper
subface labels; the relation is exactly its own lower boundary. -/
theorem lowerDomain_eq_relation_of_rank_lt (P : Labeling V s a)
    (p : Profile I s a) (X : Finset I) (hX : s < X.card) :
    lowerDomain (relation P p) X = relation P p X := by
  ext x
  rw [mem_lowerDomain_relation_iff, mem_relation]
  constructor
  · intro hx Y hYX
    exact hx Y hYX (((mem_completeFaces s Y.val).mp Y.property).2.trans_lt hX)
  · intro hx Y hYX _
    exact hx Y hYX

/-- Each new-rank boundary is an actual fibre of the lower profile map. -/
theorem lowerDomain_eq_fiber_restrict_of_rank_lt (P : Labeling V s a)
    (p : Profile I s a) (X : Finset I) (hX : s < X.card) :
    lowerDomain (relation P p) X = fiber (P.restrict X) (restrictProfile p X) := by
  rw [lowerDomain_eq_relation_of_rank_lt P p X hX, fiber_restrict_eq_relation]

end SingletonTransfer.Regularity.ComplexPartition
